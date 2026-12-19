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


/-! ### Auxiliary lemmas for the leaves R1, R2 and R3 -/

section Split118SieveTwoRemainderAux

open MeasureTheory
/-! ### Helpers for the leaves R2 and R3: analysis of `li118`, harmonic sums -/

private lemma log_pos_of_two_le {t : ℝ} (ht : 2 ≤ t) : 0 < Real.log t := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_le_log (by norm_num : (0:ℝ) < 2) ht
  linarith

private lemma inv_log_nonneg_of_two_le {t : ℝ} (ht : 2 ≤ t) : 0 ≤ 1 / Real.log t :=
  div_nonneg zero_le_one (log_pos_of_two_le ht).le

private lemma inv_log_le_two {t : ℝ} (ht : 2 ≤ t) : 1 / Real.log t ≤ 2 := by
  rw [div_le_iff₀ (log_pos_of_two_le ht)]
  linarith [log_pos_of_two_le ht, Real.log_two_gt_d9,
    Real.log_le_log (by norm_num : (0:ℝ) < 2) ht]

private lemma continuousOn_inv_log :
    ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) {x : ℝ | 2 ≤ x} := by
  refine ContinuousOn.inv₀ (continuousOn_log.mono ?_) (fun x hx => ?_)
  · intro x hx
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) hx)
  · exact ne_of_gt (log_pos_of_two_le hx)

private lemma intervalIntegrable_inv_log (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t) volume a b := by
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.log t) (Set.uIcc a b) := by
    refine (continuousOn_inv_log.mono ?_).congr ?_
    · intro x hx
      simp only [Set.mem_uIcc, Set.mem_setOf_eq] at hx
      rcases hx with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact le_trans ha h1
      · exact le_trans hb h1
    · intro x hx
      show 1 / Real.log x = (Real.log x)⁻¹
      rw [one_div]
  exact hcont.intervalIntegrable

private lemma li118_sub_eq {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    li118 b - li118 a = ∫ t in a..b, 1 / Real.log t := by
  unfold li118
  exact intervalIntegral.integral_interval_sub_left (intervalIntegrable_inv_log 2 b (le_refl 2) hb)
    (intervalIntegrable_inv_log 2 a (le_refl 2) ha)

private lemma li118_mono {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a ≤ b) : li118 a ≤ li118 b := by
  have h0 : 0 ≤ ∫ t in a..b, 1 / Real.log t :=
    intervalIntegral.integral_nonneg h (fun x hx => inv_log_nonneg_of_two_le (le_trans ha hx.1))
  linarith [li118_sub_eq ha hb]

private lemma li118_sub_le_of_le {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a ≤ b) :
    li118 b - li118 a ≤ 2 * (b - a) := by
  have h1 : (∫ t in a..b, 1 / Real.log t) ≤ ∫ t in a..b, (2 : ℝ) := by
    refine intervalIntegral.integral_mono_on h (intervalIntegrable_inv_log a b ha hb)
      intervalIntegrable_const (fun x hx => ?_)
    exact inv_log_le_two (le_trans ha hx.1)
  have h2 : (∫ t in a..b, (2 : ℝ)) = 2 * (b - a) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith [li118_sub_eq ha hb]

private lemma li118_diff_le {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    |li118 b - li118 a| ≤ 2 * |b - a| := by
  rcases le_total a b with h | h
  · have h1 := li118_sub_le_of_le ha hb h
    have h2 := li118_mono ha hb h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h1
  · have h1 := li118_sub_le_of_le hb ha h
    have h2 := li118_mono hb ha h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- The harmonic sum bound `∑_{i<n} 1/(i+1) ≤ 1 + log n`. -/
private lemma harmonic_le_log (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 : ℝ) / (i + 1)) ≤ 1 + Real.log n := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hshift : (∑ k ∈ Finset.range m, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) =
      ∑ i ∈ Finset.range m, (1 : ℝ) / ((i : ℝ) + 1 + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (((i + 1 : ℕ)) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [this]
  rw [hshift]
  have hz : (1 : ℝ) / ((((0 : ℕ)) : ℝ) + 1) = 1 := by norm_num
  rw [hz]
  have htel : (∑ i ∈ Finset.range m, (1 : ℝ) / ((i : ℝ) + 1 + 1)) ≤
      ∑ i ∈ Finset.range m, (Real.log ((i : ℝ) + 1 + 1) - Real.log ((i : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : (0 : ℝ) < ((i : ℝ) + 1 + 1) / ((i : ℝ) + 1) := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : 1 - (((i : ℝ) + 1 + 1) / ((i : ℝ) + 1))⁻¹ = 1 / ((i : ℝ) + 1 + 1) := by
      rw [inv_div]
      field_simp
      ring
    have h3 : Real.log (((i : ℝ) + 1 + 1) / ((i : ℝ) + 1)) =
        Real.log ((i : ℝ) + 1 + 1) - Real.log ((i : ℝ) + 1) :=
      Real.log_div (by positivity) (by positivity)
    rw [h2, h3] at h1
    exact h1
  have hsum : (∑ i ∈ Finset.range m, (Real.log ((i : ℝ) + 1 + 1) - Real.log ((i : ℝ) + 1))) =
      Real.log ((m : ℝ) + 1) := by
    have key := Finset.sum_range_sub (fun i : ℕ => Real.log ((i : ℝ) + 1)) m
    have h0' : Real.log (((0 : ℕ) : ℝ) + 1) = 0 := by simp
    simpa [h0'] using key
  rw [hsum] at htel
  have hcast : (((m + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  linarith

/-- `∑_{d ∈ Icc 1 Y} f d = ∑_{i < Y} f (i+1)`. -/
private lemma sum_Icc_one_eq_sum_range (Y : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 Y, f d = ∑ i ∈ Finset.range Y, f (i + 1) := by
  induction Y with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

private lemma sum_Icc_one_inv_le_log (Y : ℕ) :
    (∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / d) ≤ 1 + Real.log Y := by
  rw [sum_Icc_one_eq_sum_range]
  have h : (∑ i ∈ Finset.range Y, (1 : ℝ) / (((i + 1 : ℕ)) : ℝ)) =
      ∑ i ∈ Finset.range Y, (1 : ℝ) / ((i : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (((i + 1 : ℕ)) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [hc]
  rw [h]
  exact harmonic_le_log Y

/-! ### Totient and divisor sums -/

/-- `n ≤ φ(n) d(n)`, since `n / φ(n) = Π_{p ∣ n} p/(p-1) ≤ 2 ^ ω(n) ≤ d(n)`. -/
private lemma le_totient_mul_card_divisors (n : ℕ) :
    n ≤ Nat.totient n * n.divisors.card := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; simp
  have hid := Nat.totient_mul_prod_primeFactors n
  have h2 : ∏ p ∈ n.primeFactors, p ≤
      2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h3 : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors hn.ne', ← Finset.prod_const]
    refine Finset.prod_le_prod (fun p hp => ?_)
    have hp' : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
    have : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp'
    omega
  have hQ : 0 < ∏ p ∈ n.primeFactors, (p - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hmain : n * ∏ p ∈ n.primeFactors, (p - 1) ≤
      (Nat.totient n * n.divisors.card) * ∏ p ∈ n.primeFactors, (p - 1) := by
    calc n * ∏ p ∈ n.primeFactors, (p - 1)
        = Nat.totient n * ∏ p ∈ n.primeFactors, p := hid.symm
      _ ≤ Nat.totient n * (2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ Nat.totient n * (n.divisors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = (Nat.totient n * n.divisors.card) * ∏ p ∈ n.primeFactors, (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmain hQ

private lemma inv_totient_le_tau_div {k : ℕ} (hk : 1 ≤ k) :
    ((Nat.totient k : ℝ))⁻¹ ≤ (k.divisors.card : ℝ) / k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hφ : (0 : ℝ) < (Nat.totient k : ℝ) := by
    have h := Nat.totient_pos.mpr (by omega : 0 < k)
    exact_mod_cast h
  have h := le_totient_mul_card_divisors k
  have hR : (k : ℝ) ≤ (Nat.totient k : ℝ) * (k.divisors.card : ℝ) := by exact_mod_cast h
  rw [inv_eq_one_div, div_le_div_iff₀ hφ hk0]
  linarith

/-- `∑_{k ≤ Y} d(k)/k ≤ (∑_{k ≤ Y} 1/k)^2`. -/
private lemma sum_tau_div_le_sq (Y : ℕ) :
    (∑ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ) / k) ≤
      (∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / k) * (∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / k) := by
  classical
  -- step 1: each term as a sum of indicators over `d ≤ Y`
  have h1 : ∀ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ) / k
      = ∑ d ∈ Finset.Icc 1 Y, (if d ∣ k then (1 : ℝ) / k else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkY : k ≤ Y := (Finset.mem_Icc.mp hk).2
    have hfil : (Finset.Icc 1 Y).filter (fun d => d ∣ k) = k.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨-, -⟩, hd⟩
        exact ⟨hd, by omega⟩
      · rintro ⟨hd, -⟩
        have hdle : d ≤ k := Nat.le_of_dvd (by omega) hd
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), le_trans hdle hkY⟩, hd⟩
    rw [← Finset.sum_filter, hfil, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  -- step 2: reindex the multiples of `d`
  have hstep : (∑ d ∈ Finset.Icc 1 Y, ∑ k ∈ (Finset.Icc 1 Y).filter (fun k => d ∣ k), (1 : ℝ) / k)
      = ∑ d ∈ Finset.Icc 1 Y, ∑ i ∈ Finset.Icc 1 (Y / d), (1 : ℝ) / ((d * i : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd0 : 0 < d := by omega
    refine Finset.sum_bij (fun k (_ : k ∈ (Finset.Icc 1 Y).filter (fun k => d ∣ k)) => k / d)
      ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkY⟩, hdk⟩ := hk
      have hdkle : d ≤ k := Nat.le_of_dvd (by omega) hdk
      have hkd : 1 ≤ k / d := Nat.le_div_iff_mul_le hd0 |>.mpr (by simpa using hdkle)
      simp only [Finset.mem_Icc]
      exact ⟨hkd, Nat.div_le_div_right hkY⟩
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_filter] at hk1 hk2
      calc k1 = d * (k1 / d) := (Nat.mul_div_cancel' hk1.2).symm
        _ = d * (k2 / d) := by rw [heq]
        _ = k2 := Nat.mul_div_cancel' hk2.2
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      refine ⟨d * i, ?_, Nat.mul_div_right i hd0⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hle : i * d ≤ Y := Nat.le_div_iff_mul_le hd0 |>.mp hi.2
      refine ⟨⟨?_, by nlinarith⟩, dvd_mul_right d i⟩
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · intro k hk
      simp only [Finset.mem_filter] at hk
      have hdm : d * (k / d) = k := Nat.mul_div_cancel' hk.2
      show (1 : ℝ) / k = 1 / ((d * (k / d) : ℕ) : ℝ)
      rw [hdm]
  calc (∑ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ) / k)
      = ∑ k ∈ Finset.Icc 1 Y, ∑ d ∈ Finset.Icc 1 Y, (if d ∣ k then (1 : ℝ) / k else 0) :=
        Finset.sum_congr rfl h1
    _ = ∑ d ∈ Finset.Icc 1 Y, ∑ k ∈ Finset.Icc 1 Y, (if d ∣ k then (1 : ℝ) / k else 0) :=
        Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 Y, ∑ k ∈ (Finset.Icc 1 Y).filter (fun k => d ∣ k), (1 : ℝ) / k := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ d ∈ Finset.Icc 1 Y, ∑ i ∈ Finset.Icc 1 (Y / d), (1 : ℝ) / ((d * i : ℕ) : ℝ) := hstep
    _ ≤ ∑ d ∈ Finset.Icc 1 Y, ((d : ℝ))⁻¹ * (∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / k) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hfac : (∑ i ∈ Finset.Icc 1 (Y / d), (1 : ℝ) / ((d * i : ℕ) : ℝ))
            = ((d : ℝ))⁻¹ * ∑ i ∈ Finset.Icc 1 (Y / d), (1 : ℝ) / i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcast : ((d * i : ℕ) : ℝ) = (d : ℝ) * (i : ℝ) := by push_cast; ring
          rw [hcast, one_div, one_div, mul_inv]
        rw [hfac]
        have hsum2 : (∑ i ∈ Finset.Icc 1 (Y / d), (1 : ℝ) / i)
            ≤ ∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro i hi
            simp only [Finset.mem_Icc] at hi ⊢
            exact ⟨hi.1, le_trans hi.2 (Nat.div_le_self Y d)⟩
          · intro i _ _; positivity
        exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = (∑ d ∈ Finset.Icc 1 Y, (1 : ℝ) / d) * (∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / k) := by
        rw [← Finset.sum_mul]
        simp only [one_div]

private lemma sum_tau_div_le (Y : ℕ) :
    (∑ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ) / k) ≤ (1 + Real.log Y) ^ 2 := by
  have hY0 : (0:ℝ) ≤ 1 + Real.log Y := by
    have := Real.log_natCast_nonneg Y; linarith
  have hA : (∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / k) ≤ 1 + Real.log Y := sum_Icc_one_inv_le_log Y
  have hA0 : (0:ℝ) ≤ ∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / k := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk1
    positivity
  calc (∑ k ∈ Finset.Icc 1 Y, (k.divisors.card : ℝ) / k)
      ≤ (∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / k) * (∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / k) :=
        sum_tau_div_le_sq Y
    _ ≤ (1 + Real.log Y) * (1 + Real.log Y) := by
        exact mul_le_mul hA hA hA0 hY0
    _ = (1 + Real.log Y) ^ 2 := by ring

private lemma sum_inv_totient_le (Y : ℕ) :
    (∑ k ∈ Finset.Icc 1 Y, ((Nat.totient k : ℝ))⁻¹) ≤ (1 + Real.log Y) ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) (sum_tau_div_le Y)
  exact inv_totient_le_tau_div (Finset.mem_Icc.mp hk).1

/-! ### The set `E` of page 602: membership, size, prime factors -/

private lemma mem_caiE118Two {N e : ℕ} (he : e ∈ caiE118Two N) :
    ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ e = p1 * p2 ∧ z1 N ≤ (p1 : ℝ) ∧ (p1 : ℝ) < z2 N ∧
      z2 N ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((N : ℝ) / p1) ^ (1 / 2 : ℝ) ∧ Nat.Coprime e N := by
  simp only [caiE118Two, Finset.mem_filter, Finset.mem_range] at he
  obtain ⟨-, p1, -, p2, -, hp1, hp2, heq, h1, h2, h3, h4, h5⟩ := he
  exact ⟨p1, p2, hp1, hp2, heq, h1, h2, h3, h4, heq.symm ▸ h5⟩

private lemma caiE118Two_pos {N e : ℕ} (he : e ∈ caiE118Two N) : 0 < e := by
  obtain ⟨p1, p2, hp1, hp2, rfl, -⟩ := mem_caiE118Two he
  exact Nat.mul_pos hp1.pos hp2.pos

private lemma z1_le_z2 (N : ℕ) : z1 N ≤ z2 N := by
  unfold z1 z2
  rcases lt_or_ge N 2 with h | h
  · interval_cases N <;> norm_num
  · exact (Real.rpow_le_rpow_left_iff (by exact_mod_cast h)).mpr (by norm_num)

private lemma caiE118Two_le {N e : ℕ} (hN : 2 ≤ N) (he : e ∈ caiE118Two N) :
    (e : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by
  obtain ⟨p1, p2, hp1, hp2, rfl, h1, h2, h3, h4, -⟩ := mem_caiE118Two he
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
  have hp1ge : (1 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp1.one_le
  have hp1_le : (p1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    refine le_trans h2.le ?_
    unfold z2
    exact (Real.rpow_le_rpow_left_iff hN1).mpr (by norm_num)
  have hp2_le : (p2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    refine le_trans h4.le ?_
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    rw [div_le_iff₀ hp1pos]
    nlinarith
  have hcast : ((p1 * p2 : ℕ) : ℝ) = (p1 : ℝ) * (p2 : ℝ) := by push_cast; ring
  rw [hcast]
  calc (p1 : ℝ) * (p2 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul hp1_le hp2_le (by positivity) (by positivity)
    _ = (N : ℝ) ^ (1 / 3 + 1 / 2 : ℝ) := by rw [Real.rpow_add hNpos]
    _ ≤ (N : ℝ) ^ (5 / 6 : ℝ) :=
        (Real.rpow_le_rpow_left_iff hN1).mpr (by norm_num)

private lemma caiE118Two_primeFactors_ge {N e q : ℕ} (he : e ∈ caiE118Two N)
    (hq : q ∈ e.primeFactors) : z1 N ≤ (q : ℝ) := by
  obtain ⟨p1, p2, hp1, hp2, rfl, h1, h2, h3, h4, -⟩ := mem_caiE118Two he
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvd : q ∣ p1 * p2 := Nat.dvd_of_mem_primeFactors hq
  rcases (hqprime.dvd_mul).mp hqdvd with h | h
  · have hqeq : q = p1 := (Nat.prime_dvd_prime_iff_eq hqprime hp1).mp h
    rw [hqeq]; exact h1
  · have hqeq : q = p2 := (Nat.prime_dvd_prime_iff_eq hqprime hp2).mp h
    rw [hqeq]; exact le_trans (le_trans h1 h2.le) h3

private lemma caiE118Two_primeFactors_card_le {N e : ℕ} (he : e ∈ caiE118Two N) :
    e.primeFactors.card ≤ 2 := by
  obtain ⟨p1, p2, hp1, hp2, rfl, h1, h2, h3, h4, h5⟩ := mem_caiE118Two he
  have hsub : (p1 * p2).primeFactors ⊆ {p1, p2} := by
    intro q hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ p1 * p2 := Nat.dvd_of_mem_primeFactors hq
    rcases (hqprime.dvd_mul).mp hqdvd with h | h
    · rw [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqprime hp1).mp h)
    · rw [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr ((Nat.prime_dvd_prime_iff_eq hqprime hp2).mp h)
  calc (p1 * p2).primeFactors.card ≤ ({p1, p2} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := by
        have h := Finset.card_insert_le p1 ({p2} : Finset ℕ)
        simp only [Finset.card_singleton] at h
        simpa using h

private lemma exists_prime_dvd_of_not_coprime {e d : ℕ} (h : ¬ Nat.Coprime e d) :
    ∃ m, m.Prime ∧ m ∣ e ∧ m ∣ d := by
  have hg : Nat.gcd e d ≠ 1 := fun h1 => h (Nat.coprime_iff_gcd_eq_one.mpr h1)
  obtain ⟨m, hm, hmd⟩ := Nat.exists_prime_and_dvd hg
  exact ⟨m, hm, dvd_trans hmd (Nat.gcd_dvd_left e d), dvd_trans hmd (Nat.gcd_dvd_right e d)⟩

/-- A finset of naturals all `≤ B` and all congruent to `r` modulo `d > 0` has at most
`B / d + 1` elements. -/
private lemma card_le_div_add_one {B d r : ℕ} (hd : 0 < d) {S : Finset ℕ}
    (hsub : ∀ e ∈ S, e ≤ B) (hmod : ∀ e ∈ S, e % d = r % d) :
    (S.card : ℝ) ≤ (B : ℝ) / d + 1 := by
  have hinj : Set.InjOn (fun e : ℕ => e / d) ↑S := by
    intro e1 h1 e2 h2 heq
    have h1' := Nat.div_add_mod e1 d
    have h2' := Nat.div_add_mod e2 d
    have heq' : e1 / d = e2 / d := heq
    rw [hmod e1 (Finset.mem_coe.mp h1)] at h1'
    rw [hmod e2 (Finset.mem_coe.mp h2)] at h2'
    rw [heq'] at h1'
    omega
  have himg : S.image (fun e => e / d) ⊆ Finset.range (B / d + 1) := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (hsub e he))
  have hcard : S.card ≤ B / d + 1 := by
    have h1 : (S.image (fun e => e / d)).card = S.card := Finset.card_image_of_injOn hinj
    have h2 := Finset.card_le_card himg
    rw [Finset.card_range] at h2
    omega
  have hcast : ((S.card : ℕ) : ℝ) ≤ ((B / d + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  have hdiv : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / d := Nat.cast_div_le
  push_cast at hcast
  linarith

/-- `1/φ(m k) ≤ (2/m) / φ(k)` for a prime `m` and `k ≥ 1`. -/
private lemma inv_totient_mul_le {m k : ℕ} (hm : m.Prime) (hk : 1 ≤ k) :
    ((Nat.totient (m * k) : ℝ))⁻¹ ≤ (2 / (m : ℝ)) * ((Nat.totient k : ℝ))⁻¹ := by
  have hm2 : 2 ≤ m := hm.two_le
  have hk0 : 0 < k := by omega
  have hφk : (0 : ℝ) < (Nat.totient k : ℝ) := by
    have h := Nat.totient_pos.mpr hk0
    exact_mod_cast h
  have hφm : (m : ℝ) / 2 ≤ (Nat.totient m : ℝ) := by
    rw [Nat.totient_prime hm]
    have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
    rw [h1]
    have h2 : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm2
    linarith
  have hsup : (Nat.totient m : ℝ) * (Nat.totient k : ℝ) ≤ (Nat.totient (m * k) : ℝ) := by
    have h := Nat.totient_super_multiplicative m k
    exact_mod_cast h
  have hpos : (0 : ℝ) < (m : ℝ) * (Nat.totient k : ℝ) / 2 := by positivity
  have hle : (m : ℝ) * (Nat.totient k : ℝ) / 2 ≤ (Nat.totient (m * k) : ℝ) := by nlinarith
  have h1 : (1 : ℝ) / (Nat.totient (m * k) : ℝ) ≤ 1 / ((m : ℝ) * (Nat.totient k : ℝ) / 2) :=
    one_div_le_one_div_of_le hpos hle
  have h2 : (1 : ℝ) / ((m : ℝ) * (Nat.totient k : ℝ) / 2) =
      (2 / (m : ℝ)) * (1 / (Nat.totient k : ℝ)) := by
    field_simp
  rw [h2] at h1
  simpa only [inv_eq_one_div] using h1

/-- Sums of `1/φ` over the multiples of a prime `m` up to `Y`. -/
private lemma sum_inv_totient_mul_le {m Y : ℕ} (hm : m.Prime) :
    (∑ d ∈ (Finset.Icc 1 Y).filter (fun d => m ∣ d), ((Nat.totient d : ℝ))⁻¹)
      ≤ (2 / (m : ℝ)) * (1 + Real.log Y) ^ 2 := by
  classical
  have hm0 : 0 < m := hm.pos
  have hbij : (∑ d ∈ (Finset.Icc 1 Y).filter (fun d => m ∣ d), ((Nat.totient d : ℝ))⁻¹)
      = ∑ k ∈ Finset.Icc 1 (Y / m), ((Nat.totient (m * k) : ℝ))⁻¹ := by
    refine Finset.sum_bij (fun d (_ : d ∈ (Finset.Icc 1 Y).filter (fun d => m ∣ d)) => d / m)
      ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨hd1, hdY⟩, hmd⟩ := hd
      have hdle : m ≤ d := Nat.le_of_dvd (by omega) hmd
      have hkd : 1 ≤ d / m := Nat.le_div_iff_mul_le hm0 |>.mpr (by simpa using hdle)
      simp only [Finset.mem_Icc]
      exact ⟨hkd, Nat.div_le_div_right hdY⟩
    · intro d1 hd1 d2 hd2 heq
      simp only [Finset.mem_filter] at hd1 hd2
      calc d1 = m * (d1 / m) := (Nat.mul_div_cancel' hd1.2).symm
        _ = m * (d2 / m) := by rw [heq]
        _ = d2 := Nat.mul_div_cancel' hd2.2
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨m * k, ?_, Nat.mul_div_right k hm0⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hle : k * m ≤ Y := Nat.le_div_iff_mul_le hm0 |>.mp hk.2
      refine ⟨⟨?_, by nlinarith⟩, dvd_mul_right m k⟩
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · intro d hd
      simp only [Finset.mem_filter] at hd
      have hdm : m * (d / m) = d := Nat.mul_div_cancel' hd.2
      show ((Nat.totient d : ℝ))⁻¹ = ((Nat.totient (m * (d / m)) : ℝ))⁻¹
      rw [hdm]
  rw [hbij]
  have hterm : ∀ k ∈ Finset.Icc 1 (Y / m),
      ((Nat.totient (m * k) : ℝ))⁻¹ ≤ (2 / (m : ℝ)) * ((Nat.totient k : ℝ))⁻¹ :=
    fun k hk => inv_totient_mul_le hm (Finset.mem_Icc.mp hk).1
  calc (∑ k ∈ Finset.Icc 1 (Y / m), ((Nat.totient (m * k) : ℝ))⁻¹)
      ≤ ∑ k ∈ Finset.Icc 1 (Y / m), (2 / (m : ℝ)) * ((Nat.totient k : ℝ))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (2 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 (Y / m), ((Nat.totient k : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ (2 / (m : ℝ)) * (1 + Real.log (((Y / m : ℕ)) : ℝ)) ^ 2 := by
        have h0 : (0:ℝ) ≤ 2 / (m:ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left (sum_inv_totient_le (Y / m)) h0
    _ ≤ (2 / (m : ℝ)) * (1 + Real.log Y) ^ 2 := by
        have h0 : (0:ℝ) ≤ 2 / (m:ℝ) := by positivity
        refine mul_le_mul_of_nonneg_left ?_ h0
        have hlog : Real.log (((Y / m : ℕ)) : ℝ) ≤ Real.log Y := by
          rcases Nat.eq_zero_or_pos (Y / m) with h | h
          · rw [h]; simp [Real.log_natCast_nonneg]
          · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self Y m)
        have h1 : (0:ℝ) ≤ 1 + Real.log (((Y / m : ℕ)) : ℝ) := by
          have := Real.log_natCast_nonneg (Y / m); linarith
        nlinarith [hlog, h1]

/-- The harmonic bound over the set `E`. -/
private lemma sum_inv_caiE118Two_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ e ∈ caiE118Two N, (1 : ℝ) / e) ≤ 1 + Real.log N := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (sum_Icc_one_inv_le_log N)
  · intro e he
    have h1 := caiE118Two_pos he
    have h2 : e ≤ N := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp he).1
      omega
    simp only [Finset.mem_Icc]
    omega
  · intro e _ _
    positivity

/-- `c ≤ N ^ (1/k)` when `c ^ k ≤ N`. -/
private lemma le_rpow_one_div_nat {c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : 0 < k) {N : ℝ}
    (h : c ^ k ≤ N) : c ≤ N ^ (1/(k:ℝ)) := by
  have key : c = (c ^ ((k:ℝ))) ^ (1/(k:ℝ)) := by
    rw [← Real.rpow_mul hc, mul_one_div, div_self (by positivity : ((k:ℝ)) ≠ 0), Real.rpow_one]
  rw [Real.rpow_natCast] at key
  calc c = (c ^ k) ^ (1/(k:ℝ)) := key
    _ ≤ N ^ (1/(k:ℝ)) := Real.rpow_le_rpow (by positivity) h (by positivity)

private lemma four_le_rpow_one_sixth {N : ℝ} (hN : 4096 ≤ N) : (4:ℝ) ≤ N ^ (1/6:ℝ) :=
  le_rpow_one_div_nat (c := 4) (k := 6) (by norm_num) (by norm_num)
    (by rw [show (4:ℝ)^6 = 4096 by norm_num]; exact hN)

private lemma two_le_rpow_one_twentieth {N : ℝ} (hN : 1048576 ≤ N) : (2:ℝ) ≤ N ^ (1/20:ℝ) :=
  le_rpow_one_div_nat (c := 2) (k := 20) (by norm_num) (by norm_num)
    (by rw [show (2:ℝ)^20 = 1048576 by norm_num]; exact hN)


end Split118SieveTwoRemainderAux

/-! ### display 4.12: `R1` reduced to Wu's mean value theorem -/

private lemma caiE118Two_coprime {N e : ℕ} (he : e ∈ caiE118Two N) : Nat.Coprime e N := by
  obtain ⟨p1, p2, -, -, -, -, -, -, -, h8⟩ := mem_caiE118Two he
  exact h8

private lemma caiE118Two_four_le {N e : ℕ} (he : e ∈ caiE118Two N) : 4 ≤ e := by
  obtain ⟨p1, p2, hp1, hp2, rfl, -⟩ := mem_caiE118Two he
  have h1 := hp1.two_le
  have h2 := hp2.two_le
  nlinarith

private lemma caiE118Two_mem_Icc {N e : ℕ} (he : e ∈ caiE118Two N) :
    e ∈ Finset.Icc 1 N := by
  have h1 := caiE118Two_pos he
  have h2 := Finset.mem_range.mp (Finset.mem_filter.mp he).1
  simp only [Finset.mem_Icc]
  omega

private lemma caiE118Two_mem_Icc_rpow {N : ℕ} (hN : 2 ≤ N) {e : ℕ}
    (he : e ∈ caiE118Two N) : e ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (5 / 6 : ℝ)⌋₊ := by
  have h1 := caiE118Two_pos he
  have h2 : (e : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := caiE118Two_le hN he
  simp only [Finset.mem_Icc]
  exact ⟨by omega, Nat.le_floor h2⟩

/-- If `(e, N) = 1` and `e` divides `N` then `e = 1`. -/
private lemma eq_one_of_coprime_of_dvd {e N : ℕ} (hcop : Nat.Coprime e N) (he : e ∣ N) :
    e = 1 := by
  have h1 : e ∣ Nat.gcd e N := Nat.dvd_gcd (dvd_refl e) he
  rw [Nat.Coprime.gcd_eq_one hcop] at h1
  exact Nat.dvd_one.mp h1

/-- `d ∣ N - m` and `m ≡ N [MOD d]` agree when `m ≤ N`. -/
private lemma dvd_sub_iff_modeq {d N m : ℕ} (hm : m ≤ N) : d ∣ N - m ↔ m ≡ N [MOD d] :=
  (Nat.modEq_iff_dvd' hm).symm

/-- `2 ≤ (N - N^0.95)/e` for `e` in `E` and `N ≥ 2^20`. -/
private lemma two_le_lo_div {N : ℕ} (hN : 2 ^ 20 ≤ N) {e : ℕ} (he : e ∈ caiE118Two N) :
    2 ≤ ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ) := by
  have hN2 : 2 ≤ N := le_trans (by norm_num : 2 ≤ 2 ^ 20) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hepos : (0 : ℝ) < (e : ℝ) := by
    have := caiE118Two_pos he
    exact_mod_cast this
  have he5 : (e : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := caiE118Two_le hN2 he
  have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) :=
    four_le_rpow_one_sixth (by exact_mod_cast (le_trans (by norm_num : 4096 ≤ 2 ^ 20) hN))
  have hfive : (0 : ℝ) < (N : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hprod : (N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have htwo20 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) :=
    two_le_rpow_one_twentieth
      (by exact_mod_cast (le_trans (by norm_num : 1048576 ≤ 2 ^ 20) hN))
  have hkey2 : 2 * (N : ℝ) ^ (0.95 : ℝ) ≤ (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left htwo20
      (show (0 : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) by positivity)
    have h1 : (N : ℝ) ^ (0.95 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    linarith [hmul, h1]
  rw [le_div_iff₀ hepos]
  nlinarith [he5, h4, hprod, hfive, hkey2]

/-- `2 ≤ N/e` for `e` in `E` and `N ≥ 2^20`. -/
private lemma two_le_N_div {N : ℕ} (hN : 2 ^ 20 ≤ N) {e : ℕ} (he : e ∈ caiE118Two N) :
    2 ≤ (N : ℝ) / (e : ℝ) := by
  have hN2 : 2 ≤ N := le_trans (by norm_num : 2 ≤ 2 ^ 20) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hepos : (0 : ℝ) < (e : ℝ) := by
    have := caiE118Two_pos he
    exact_mod_cast this
  have he5 : (e : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := caiE118Two_le hN2 he
  have h4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 6 : ℝ) :=
    four_le_rpow_one_sixth (by exact_mod_cast (le_trans (by norm_num : 4096 ≤ 2 ^ 20) hN))
  have hfive : (0 : ℝ) < (N : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hprod : (N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  rw [le_div_iff₀ hepos]
  nlinarith [he5, h4, hprod, hfive]

/-- For `e` in `E` and any `d`, the set of primes counted by Cai at page 603 display 4.12
coincides with the set counted by Wu's `H_1` at `z = N - N^0.95`, `h = N^0.95`: the two differ
only in the upper endpoint (`e p < N` against `e p ≤ N`, impossible to differ since `e p = N`
with `(e, N) = 1` forces `e = 1` while `e` in `E` has `e ≥ 4`) and in the shape of the
congruence (`d ∣ N - e p` against `e p ≡ N (mod d)`, the same condition for `e p ≤ N`). -/
private lemma R1set_eq_wuSet {N : ℕ} {e : ℕ} (he : e ∈ caiE118Two N) (d : ℕ) :
    (range (N + 1)).filter (fun p => p.Prime ∧
        (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)
      = (range (N + 1)).filter (fun p => p.Prime ∧
        (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧
          ((e * p : ℕ) : ℝ) ≤ (N : ℝ) ∧ e * p ≡ N [MOD d]) := by
  classical
  have hcop : Nat.Coprime e N := caiE118Two_coprime he
  have he4 : 4 ≤ e := caiE118Two_four_le he
  refine Finset.filter_congr fun p _ => ?_
  constructor
  · rintro ⟨hpp, hlo, hlt, hdiv⟩
    exact ⟨hpp, hlo, by exact_mod_cast hlt.le, (dvd_sub_iff_modeq hlt.le).mp hdiv⟩
  · rintro ⟨hpp, hlo, hle, hmod⟩
    have hle' : e * p ≤ N := by exact_mod_cast hle
    have hne : e * p ≠ N := by
      intro h
      have he1 : e = 1 := eq_one_of_coprime_of_dvd hcop (h ▸ dvd_mul_right e p)
      omega
    exact ⟨hpp, hlo, lt_of_le_of_ne hle' hne, (dvd_sub_iff_modeq hle').mpr hmod⟩

/-- Wu 1993, Theoreme 2, display 1.7 page 111, in the form Cai uses at page 603 display 4.12:
`theta = 0.95`, `beta = 5/6`, `z = N - N^0.95`, `h = N^0.95`, residue `a = N`, moduli up to the
level `D = N^0.45/log^B N` of display 4.10, coefficients bounded by one with the size constant
fixed so that `K` is independent of the coefficient sequence. The counted object is Wu's `H_1`
with the strict lower endpoint `z < l p` and the congruence `l p ≡ N (mod d)`. This hypothesis is
`leaf_split118_wu_theorem2_bdd` (Split118SieveThree.lean) specialised to one `theta` and `z`, and
that leaf is a CITED wall, so it is taken here as a hypothesis rather than proved. -/
private theorem leaf118TwoR_R1_of_wu
    (hwu : ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        (∑ n ∈ Finset.Icc 1 N, g n ^ 2 / (n : ℝ) ≤ 1 + Real.log N) →
        (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Nat.Coprime d N),
          abs (∑ e ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (5 / 6 : ℝ)⌋₊).filter (fun e => Nat.Coprime e d),
            g e * (((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧
                ((e * p : ℕ) : ℝ) ≤ (N : ℝ) ∧ e * p ≡ N [MOD d])).card : ℕ) : ℝ) -
          1 / (Nat.totient d : ℝ) * (∫ t in ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ)..(N : ℝ) / (e : ℝ),
                1 / Real.log t)))) ≤
          K * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5)) :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        |∑ e ∈ (caiE118Two N).filter (fun e => Nat.Coprime e d),
          ((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ) -
            (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) /
              (Nat.totient d : ℝ))|) ≤
        K * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5) := by
  classical
  obtain ⟨B, hB, K, hK, N0, hN0⟩ := hwu
  refine ⟨B, hB, K, max N0 (2 ^ 20), fun N hEven hN => ?_⟩
  have hN0' : N0 ≤ N := (le_max_left _ _).trans hN
  have hNb : 2 ^ 20 ≤ N := (le_max_right _ _).trans hN
  have hN2 : 2 ≤ N := le_trans (by norm_num : 2 ≤ 2 ^ 20) hNb
  set g : ℕ → ℝ := fun n => if n ∈ caiE118Two N then 1 else 0 with hgdef
  have hg1 : ∀ n, |g n| ≤ 1 := by
    intro n
    simp only [hgdef]
    split_ifs <;> norm_num
  have hcoe : (∑ n ∈ Finset.Icc 1 N, g n ^ 2 / (n : ℝ)) ≤ 1 + Real.log N := by
    have hterm : ∀ n : ℕ, g n ^ 2 / (n : ℝ) = if n ∈ caiE118Two N then 1 / (n : ℝ) else 0 := by
      intro n
      simp only [hgdef]
      split_ifs with h <;> simp
    have hfil : (Finset.Icc 1 N).filter (fun n => n ∈ caiE118Two N) = caiE118Two N := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨caiE118Two_mem_Icc h, h⟩⟩
    rw [Finset.sum_congr rfl (fun n _ => hterm n), ← Finset.sum_filter, hfil]
    exact sum_inv_caiE118Two_le (by omega)
  have hkey := hN0 N hN0' g hg1 hcoe
  refine le_trans ?_ hkey
  -- termwise: for every modulus in R1's range the two absolute values agree
  have hinner : ∀ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter
      (fun d => Squarefree d ∧ Nat.Coprime d N),
      |∑ e ∈ (caiE118Two N).filter (fun e => Nat.Coprime e d), ((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ) -
            (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) /
              (Nat.totient d : ℝ))| =
      abs (∑ e ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (5 / 6 : ℝ)⌋₊).filter (fun e => Nat.Coprime e d),
        g e * (((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧
                ((e * p : ℕ) : ℝ) ≤ (N : ℝ) ∧ e * p ≡ N [MOD d])).card : ℕ) : ℝ) -
          1 / (Nat.totient d : ℝ) * (∫ t in ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ)..(N : ℝ) / (e : ℝ),
                1 / Real.log t))) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    congr 1
    have hterm : ∀ e ∈ caiE118Two N,
        ((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ) -
            (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) /
              (Nat.totient d : ℝ))
          = (((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧
                ((e * p : ℕ) : ℝ) ≤ (N : ℝ) ∧ e * p ≡ N [MOD d])).card : ℕ) : ℝ) -
          1 / (Nat.totient d : ℝ) * (∫ t in ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ)..(N : ℝ) / (e : ℝ),
                1 / Real.log t)) := by
      intro e he
      have hset := R1set_eq_wuSet he d
      have hcard : ((range (N + 1)).filter (fun p => p.Prime ∧
            (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧
              d ∣ N - e * p)).card
          = ((range (N + 1)).filter (fun p => p.Prime ∧
            (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧
              ((e * p : ℕ) : ℝ) ≤ (N : ℝ) ∧ e * p ≡ N [MOD d])).card := by
        rw [hset]
      have hint : (∫ t in ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ)..(N : ℝ) / (e : ℝ),
            1 / Real.log t) = li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e) := by
        rw [← li118_sub_eq (two_le_lo_div hNb he) (two_le_N_div hNb he)]
      rw [hcard, hint]
      ring
    have hsupp : (∑ e ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (5 / 6 : ℝ)⌋₊).filter (fun e => Nat.Coprime e d),
        g e * (((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧
                ((e * p : ℕ) : ℝ) ≤ (N : ℝ) ∧ e * p ≡ N [MOD d])).card : ℕ) : ℝ) -
          1 / (Nat.totient d : ℝ) * (∫ t in ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ)..(N : ℝ) / (e : ℝ),
                1 / Real.log t))) = ∑ e ∈ (caiE118Two N).filter (fun e => Nat.Coprime e d), (((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧
                ((e * p : ℕ) : ℝ) ≤ (N : ℝ) ∧ e * p ≡ N [MOD d])).card : ℕ) : ℝ) -
          1 / (Nat.totient d : ℝ) * (∫ t in ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ)..(N : ℝ) / (e : ℝ),
                1 / Real.log t)) := by
      have h1 : ∀ e : ℕ, g e * (((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧
                ((e * p : ℕ) : ℝ) ≤ (N : ℝ) ∧ e * p ≡ N [MOD d])).card : ℕ) : ℝ) -
          1 / (Nat.totient d : ℝ) * (∫ t in ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ)..(N : ℝ) / (e : ℝ),
                1 / Real.log t)) = if e ∈ caiE118Two N then (((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧
                ((e * p : ℕ) : ℝ) ≤ (N : ℝ) ∧ e * p ≡ N [MOD d])).card : ℕ) : ℝ) -
          1 / (Nat.totient d : ℝ) * (∫ t in ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ)..(N : ℝ) / (e : ℝ),
                1 / Real.log t)) else 0 := by
        intro e
        simp only [hgdef]
        split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl (fun e _ => h1 e), ← Finset.sum_filter]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨-, hcop⟩, hE⟩
        exact ⟨hE, hcop⟩
      · rintro ⟨hE, hcop⟩
        exact ⟨⟨caiE118Two_mem_Icc_rpow hN2 hE, hcop⟩, hE⟩
    calc (∑ e ∈ (caiE118Two N).filter (fun e => Nat.Coprime e d), ((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ) -
            (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) /
              (Nat.totient d : ℝ)))
        = ∑ e ∈ (caiE118Two N).filter (fun e => Nat.Coprime e d), (((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧
                ((e * p : ℕ) : ℝ) ≤ (N : ℝ) ∧ e * p ≡ N [MOD d])).card : ℕ) : ℝ) -
          1 / (Nat.totient d : ℝ) * (∫ t in ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ)..(N : ℝ) / (e : ℝ),
                1 / Real.log t)) :=
          Finset.sum_congr rfl (fun e he => hterm e (Finset.mem_filter.mp he).1)
      _ = ∑ e ∈ (Finset.Icc 1 ⌊(N : ℝ) ^ (5 / 6 : ℝ)⌋₊).filter (fun e => Nat.Coprime e d),
            g e * (((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧
                ((e * p : ℕ) : ℝ) ≤ (N : ℝ) ∧ e * p ≡ N [MOD d])).card : ℕ) : ℝ) -
          1 / (Nat.totient d : ℝ) * (∫ t in ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / (e : ℝ)..(N : ℝ) / (e : ℝ),
                1 / Real.log t)) := hsupp.symm
  rw [Finset.sum_congr rfl hinner]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun d hd => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2.2⟩)
    (fun d _ _ => abs_nonneg _)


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

/-! ### display 4.11: the remainder `R2` -/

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
  classical
  -- the log-versus-power comparison
  have hev : ∀ᶠ N : ℕ in Filter.atTop, (64 : ℝ) * Real.log N ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    have h1 : (fun x : ℝ => Real.log x) =o[Filter.atTop] (fun x : ℝ => x ^ (1/20:ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have h1n : (fun n : ℕ => Real.log n) =o[Filter.atTop] (fun n : ℕ => (n:ℝ) ^ (1/20:ℝ)) :=
      h1.comp_tendsto tendsto_natCast_atTop_atTop
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, Real.log n / (n:ℝ)^(1/20:ℝ) < 1/64 :=
      h1n.tendsto_div_nhds_zero.eventually (isOpen_Iio.mem_nhds (by norm_num))
    filter_upwards [h2, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0:ℝ) < (n:ℝ)^(1/20:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn1) _
    rw [div_lt_iff₀ hn0] at hn
    linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, max N0 1048576, fun N hEven hN => ?_⟩
  have hNn : 1048576 ≤ N := le_trans (le_max_right _ _) hN
  have hN0' : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hlogbound : (64:ℝ) * Real.log N ≤ (N:ℝ) ^ (1/20:ℝ) := hN0 N hN0'
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1:ℝ) < (N:ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hNbig : (1048576:ℝ) ≤ (N:ℝ) := by exact_mod_cast hNn
  have hlog1 : (1:ℝ) ≤ Real.log N := by
    have h8 : (8:ℝ) ≤ (N:ℝ) := by exact_mod_cast (by omega : 8 ≤ N)
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 8) h8
    have h2 : Real.log (8:ℝ) = 3 * Real.log 2 := by
      rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
      push_cast; ring
    rw [h2] at h
    linarith [Real.log_two_gt_d9]
  have hlogpos : (0:ℝ) < Real.log N := by linarith
  -- numeric consequences
  have hfour : (4:ℝ) ≤ (N:ℝ)^(1/6:ℝ) := four_le_rpow_one_sixth (by linarith)
  have htwo : (2:ℝ) ≤ (N:ℝ)^(1/20:ℝ) := two_le_rpow_one_twentieth hNbig
  have key1 : 4 * (N:ℝ)^(5/6:ℝ) ≤ (N:ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hfour (show (0:ℝ) ≤ (N:ℝ)^(5/6:ℝ) by positivity)
    have h1 : (N:ℝ)^(5/6:ℝ) * (N:ℝ)^(1/6:ℝ) = (N:ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    linarith [hmul, h1]
  have key2 : 2 * (N:ℝ)^(0.95:ℝ) ≤ (N:ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left htwo (show (0:ℝ) ≤ (N:ℝ)^(0.95:ℝ) by positivity)
    have h1 : (N:ℝ)^(0.95:ℝ) * (N:ℝ)^(1/20:ℝ) = (N:ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    linarith [hmul, h1]
  -- abbreviations
  set D : ℝ := caiD118Two N 0.95 B with hDdef
  set E : Finset ℕ := caiE118Two N with hEdef
  set Ds : Finset ℕ := (Finset.Icc 1 ⌊D⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N) with hDsdef
  -- `⌊D⌋ ≤ N`
  have hDle : (((⌊D⌋₊ : ℕ)) : ℝ) ≤ (N:ℝ) := by
    have hD0 : 0 ≤ D := by
      rw [hDdef]; unfold caiD118Two; positivity
    have hDsmall : D ≤ (N:ℝ) := by
      rw [hDdef]; unfold caiD118Two
      have he : (0.95:ℝ) - 1/2 = 0.45 := by norm_num
      rw [he]
      have hpow : (1:ℝ) ≤ Real.log N ^ B := Real.one_le_rpow hlog1 hB.le
      have hlogB : (0:ℝ) < Real.log N ^ B := by linarith
      rw [div_le_iff₀ hlogB]
      have h1 : (N:ℝ)^(0.45:ℝ) ≤ (N:ℝ)^(1:ℝ) :=
        (Real.rpow_le_rpow_left_iff hN1).mpr (by norm_num)
      have h2 : (0:ℝ) ≤ (N:ℝ)^(0.45:ℝ) := by positivity
      rw [Real.rpow_one] at h1
      nlinarith
    calc (((⌊D⌋₊ : ℕ)) : ℝ) ≤ D := Nat.floor_le hD0
      _ ≤ (N:ℝ) := hDsmall
  have hEpos : ∀ e ∈ E, 0 < e := fun e he => caiE118Two_pos he
  -- (i) each `|Li(N/e) - Li((N - N^θ)/e)|` is at most `2 N^θ / e`
  have hLE : ∀ e ∈ E,
      |li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)| ≤
        2 * (N:ℝ)^(0.95:ℝ) / e := by
    intro e he
    have hepos : (0:ℝ) < (e:ℝ) := by exact_mod_cast hEpos e he
    have he5 : (e:ℝ) ≤ (N:ℝ)^(5/6:ℝ) := caiE118Two_le (by omega) he
    have hb : 2 ≤ (N:ℝ)/e := by
      rw [le_div_iff₀ hepos]
      linarith [he5, key1]
    have ha : 2 ≤ ((N:ℝ) - (N:ℝ)^(0.95:ℝ))/e := by
      rw [le_div_iff₀ hepos]
      have h1 : 2 * (N:ℝ)^(5/6:ℝ) ≤ (N:ℝ)/2 := by linarith [key1]
      have h2 : (N:ℝ)^(0.95:ℝ) ≤ (N:ℝ)/2 := by linarith [key2]
      nlinarith [he5, h1, h2]
    have hdiff : |(N:ℝ)/e - ((N:ℝ) - (N:ℝ)^(0.95:ℝ))/e| = (N:ℝ)^(0.95:ℝ)/e := by
      rw [← sub_div]
      have hnum : (N:ℝ) - ((N:ℝ) - (N:ℝ)^(0.95:ℝ)) = (N:ℝ)^(0.95:ℝ) := by ring
      rw [hnum, abs_of_nonneg (by positivity)]
    calc |li118 ((N:ℝ)/e) - li118 (((N:ℝ) - (N:ℝ)^(0.95:ℝ))/e)|
        ≤ 2 * |(N:ℝ)/e - ((N:ℝ) - (N:ℝ)^(0.95:ℝ))/e| := li118_diff_le ha hb
      _ = 2 * ((N:ℝ)^(0.95:ℝ)/e) := by rw [hdiff]
      _ = 2 * (N:ℝ)^(0.95:ℝ) / e := by ring
  -- (ii) the inner sum over `d` sharing a prime factor with `e`
  have hinner : ∀ e ∈ E,
      (∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d), ((Nat.totient d : ℝ))⁻¹)
        ≤ 2 * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2) := by
    intro e he
    have hDsub : Ds.filter (fun d => ¬ Nat.Coprime e d) ⊆ Finset.Icc 1 ⌊D⌋₊ := by
      intro d hd
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    have hNp : (0:ℝ) < (N:ℝ)^(1/11:ℝ) := by positivity
    have hind : ∀ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d),
        (1:ℝ) ≤ ∑ m ∈ e.primeFactors, (if m ∣ d then (1:ℝ) else 0) := by
      intro d hd
      obtain ⟨-, hnc⟩ := Finset.mem_filter.mp hd
      obtain ⟨m, hm, hme, hmd⟩ := exists_prime_dvd_of_not_coprime hnc
      have hmem : m ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hm, hme, by have := hEpos e he; omega⟩
      have hle := Finset.single_le_sum (f := fun m' => (if m' ∣ d then (1:ℝ) else 0))
        (fun m' _ => by positivity) hmem
      rwa [if_pos hmd] at hle
    have hs1 : (∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d), ((Nat.totient d : ℝ))⁻¹)
        ≤ ∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d),
            ((Nat.totient d : ℝ))⁻¹ * (∑ m ∈ e.primeFactors, (if m ∣ d then (1:ℝ) else 0)) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have h0 : (0:ℝ) ≤ ((Nat.totient d : ℝ))⁻¹ := by positivity
      nlinarith [hind d hd]
    have hs2 : (∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d),
            ((Nat.totient d : ℝ))⁻¹ * (∑ m ∈ e.primeFactors, (if m ∣ d then (1:ℝ) else 0)))
        = ∑ m ∈ e.primeFactors, ∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d),
            ((Nat.totient d : ℝ))⁻¹ * (if m ∣ d then (1:ℝ) else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    have hs3 : ∀ m ∈ e.primeFactors, (∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d),
            ((Nat.totient d : ℝ))⁻¹ * (if m ∣ d then (1:ℝ) else 0))
        ≤ (2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2 := by
      intro m hm
      have hmprime : m.Prime := Nat.prime_of_mem_primeFactors hm
      have hmge : (N:ℝ)^(1/11:ℝ) ≤ (m:ℝ) := by
        have h := caiE118Two_primeFactors_ge he hm
        simpa [z1] using h
      have hmpos : (0:ℝ) < (m:ℝ) := by exact_mod_cast hmprime.pos
      have heq1 : (∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d),
            ((Nat.totient d : ℝ))⁻¹ * (if m ∣ d then (1:ℝ) else 0))
          = ∑ d ∈ (Ds.filter (fun d => ¬ Nat.Coprime e d)).filter (fun d => m ∣ d),
              ((Nat.totient d : ℝ))⁻¹ := by
        have hbody : ∀ d : ℕ, ((Nat.totient d : ℝ))⁻¹ * (if m ∣ d then (1:ℝ) else 0)
            = (if m ∣ d then ((Nat.totient d : ℝ))⁻¹ else 0) := by
          intro d
          by_cases h : m ∣ d <;> simp [h]
        simp only [hbody]
        rw [← Finset.sum_filter]
      rw [heq1]
      have hsub2 : (Ds.filter (fun d => ¬ Nat.Coprime e d)).filter (fun d => m ∣ d)
          ⊆ (Finset.Icc 1 ⌊D⌋₊).filter (fun d => m ∣ d) := by
        intro d hd
        exact Finset.mem_filter.mpr ⟨hDsub (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun d _ _ => by positivity)) ?_
      have hbase := sum_inv_totient_mul_le (Y := ⌊D⌋₊) hmprime
      refine le_trans hbase ?_
      have hfrac : 2 / (m:ℝ) ≤ 2 / (N:ℝ)^(1/11:ℝ) := by
        rw [div_le_div_iff₀ hmpos hNp]
        linarith
      have hlogD : Real.log (((⌊D⌋₊ : ℕ)) : ℝ) ≤ Real.log N := by
        rcases Nat.eq_zero_or_pos ⌊D⌋₊ with h | h
        · rw [h]; simp [Real.log_natCast_nonneg]
        · exact Real.log_le_log (by exact_mod_cast h) hDle
      have hs : (0:ℝ) ≤ 1 + Real.log (((⌊D⌋₊ : ℕ)) : ℝ) := by
        have := Real.log_natCast_nonneg ⌊D⌋₊; linarith
      have hsq : (1 + Real.log (((⌊D⌋₊ : ℕ)) : ℝ))^2 ≤ (1 + Real.log N)^2 := by nlinarith
      exact mul_le_mul hfrac hsq (by positivity) (by positivity)
    calc (∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d), ((Nat.totient d : ℝ))⁻¹)
        ≤ ∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d),
            ((Nat.totient d : ℝ))⁻¹ * (∑ m ∈ e.primeFactors, (if m ∣ d then (1:ℝ) else 0)) := hs1
      _ = ∑ m ∈ e.primeFactors, ∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d),
            ((Nat.totient d : ℝ))⁻¹ * (if m ∣ d then (1:ℝ) else 0) := hs2
      _ ≤ ∑ m ∈ e.primeFactors, (2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2 :=
          Finset.sum_le_sum hs3
      _ = (e.primeFactors.card : ℝ) * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2) := by
          have h0 : (0:ℝ) ≤ (2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2 := by positivity
          have hc : ((e.primeFactors.card : ℕ) : ℝ) ≤ 2 := by
            exact_mod_cast caiE118Two_primeFactors_card_le he
          exact mul_le_mul_of_nonneg_right hc h0
  -- (iii) assemble
  have hstep1 : (∑ d ∈ Ds, ∑ e ∈ E.filter (fun e => ¬ Nat.Coprime e d),
        |li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)| /
          (Nat.totient d : ℝ))
      ≤ ∑ d ∈ Ds, ∑ e ∈ E.filter (fun e => ¬ Nat.Coprime e d),
          (2 * (N:ℝ)^(0.95:ℝ) / e) / (Nat.totient d : ℝ) := by
    refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hφ : (0:ℝ) < (Nat.totient d : ℝ) := by
      have h := Nat.totient_pos.mpr (show 0 < d by omega)
      exact_mod_cast h
    have heE : e ∈ E := (Finset.mem_filter.mp he).1
    exact div_le_div_of_nonneg_right (hLE e heE) hφ.le
  have hstep2 : (∑ d ∈ Ds, ∑ e ∈ E.filter (fun e => ¬ Nat.Coprime e d),
          (2 * (N:ℝ)^(0.95:ℝ) / e) / (Nat.totient d : ℝ))
      = ∑ e ∈ E, ∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d),
          (2 * (N:ℝ)^(0.95:ℝ) / e) / (Nat.totient d : ℝ) := by
    have h1 : ∀ d ∈ Ds, (∑ e ∈ E.filter (fun e => ¬ Nat.Coprime e d),
          (2 * (N:ℝ)^(0.95:ℝ) / e) / (Nat.totient d : ℝ))
        = ∑ e ∈ E, (if ¬ Nat.Coprime e d then (2 * (N:ℝ)^(0.95:ℝ) / e) / (Nat.totient d : ℝ) else 0) := by
      intro d hd
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_filter]
  have hstep3 : (∑ e ∈ E, ∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d),
          (2 * (N:ℝ)^(0.95:ℝ) / e) / (Nat.totient d : ℝ))
      = ∑ e ∈ E, (2 * (N:ℝ)^(0.95:ℝ) / e) *
          (∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d), ((Nat.totient d : ℝ))⁻¹) := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [div_eq_mul_inv]
  have hstep4 : (∑ e ∈ E, (2 * (N:ℝ)^(0.95:ℝ) / e) *
          (∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d), ((Nat.totient d : ℝ))⁻¹))
      ≤ ∑ e ∈ E, (2 * (N:ℝ)^(0.95:ℝ) / e) *
          (2 * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2)) := by
    refine Finset.sum_le_sum fun e he => ?_
    have h0 : (0:ℝ) ≤ 2 * (N:ℝ)^(0.95:ℝ) / e := by
      have := hEpos e he
      positivity
    exact mul_le_mul_of_nonneg_left (hinner e he) h0
  have hsuminv : (∑ e ∈ E, (1:ℝ)/e) ≤ 1 + Real.log N := sum_inv_caiE118Two_le (by omega)
  have hstep5 : (∑ e ∈ E, (2 * (N:ℝ)^(0.95:ℝ) / e) *
          (2 * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2)))
      = (2 * (N:ℝ)^(0.95:ℝ)) * (2 * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2)) *
          (∑ e ∈ E, (1:ℝ)/e) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hepos : (0:ℝ) < (e:ℝ) := by
      have := hEpos e he
      exact_mod_cast this
    field_simp
  have hstep6 : (2 * (N:ℝ)^(0.95:ℝ)) * (2 * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2)) *
          (∑ e ∈ E, (1:ℝ)/e)
      ≤ (2 * (N:ℝ)^(0.95:ℝ)) * (2 * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2)) *
          (1 + Real.log N) := by
    refine mul_le_mul_of_nonneg_left hsuminv ?_
    have h0 : (0:ℝ) ≤ 1 + Real.log N := by linarith
    have hNp : (0:ℝ) ≤ (N:ℝ)^(1/11:ℝ) := by positivity
    have : (0:ℝ) ≤ 2 / (N:ℝ)^(1/11:ℝ) := by positivity
    have : (0:ℝ) ≤ (1 + Real.log N)^2 := by positivity
    positivity
  have hstep7 : (2 * (N:ℝ)^(0.95:ℝ)) * (2 * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2)) *
          (1 + Real.log N)
      ≤ 8 * (N:ℝ)^(0.95:ℝ) * ((N:ℝ)^(1/11:ℝ))⁻¹ * (1 + Real.log N)^3 := by
    have h2inv : 2 / (N:ℝ)^(1/11:ℝ) = 2 * ((N:ℝ)^(1/11:ℝ))⁻¹ := by rw [div_eq_mul_inv]
    rw [h2inv]
    exact le_of_eq (by ring)
  have hfinal : 8 * (N:ℝ)^(0.95:ℝ) * ((N:ℝ)^(1/11:ℝ))⁻¹ * (1 + Real.log N)^3
      ≤ (N:ℝ)^(10/11:ℝ) * Real.log N^2 := by
    have hcube : (1 + Real.log N)^3 ≤ 8 * Real.log N^3 := by
      have h0 : (0:ℝ) ≤ 1 + Real.log N := by linarith
      have h2L : 1 + Real.log N ≤ 2 * Real.log N := by linarith
      calc (1 + Real.log N)^3 ≤ (2 * Real.log N)^3 := pow_le_pow_left₀ h0 h2L 3
        _ = 8 * Real.log N^3 := by ring
    have hpow : (N:ℝ)^(0.95:ℝ) * ((N:ℝ)^(1/11:ℝ))⁻¹ = (N:ℝ)^(0.95 - 1/11:ℝ) := by
      rw [← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]
      norm_num
    have hpow2 : (N:ℝ)^(0.95 - 1/11:ℝ) * (N:ℝ)^(1/20:ℝ) = (N:ℝ)^(10/11:ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    have h64 : (N:ℝ)^(0.95 - 1/11:ℝ) * (64 * Real.log N) * Real.log N^2
        ≤ (N:ℝ)^(0.95 - 1/11:ℝ) * ((N:ℝ)^(1/20:ℝ) * Real.log N^2) := by
      have hmid : 64 * Real.log N * Real.log N^2 ≤ (N:ℝ)^(1/20:ℝ) * Real.log N^2 :=
        mul_le_mul_of_nonneg_right hlogbound (by positivity)
      calc (N:ℝ)^(0.95 - 1/11:ℝ) * (64 * Real.log N) * Real.log N^2
          = (N:ℝ)^(0.95 - 1/11:ℝ) * (64 * Real.log N * Real.log N^2) := by ring
        _ ≤ (N:ℝ)^(0.95 - 1/11:ℝ) * ((N:ℝ)^(1/20:ℝ) * Real.log N^2) :=
            mul_le_mul_of_nonneg_left hmid (Real.rpow_nonneg hNpos.le (0.95 - 1/11))
    calc 8 * (N:ℝ)^(0.95:ℝ) * ((N:ℝ)^(1/11:ℝ))⁻¹ * (1 + Real.log N)^3
        = 8 * ((N:ℝ)^(0.95:ℝ) * ((N:ℝ)^(1/11:ℝ))⁻¹) * (1 + Real.log N)^3 := by ring
      _ = 8 * (N:ℝ)^(0.95 - 1/11:ℝ) * (1 + Real.log N)^3 := by rw [hpow]
      _ ≤ 8 * (N:ℝ)^(0.95 - 1/11:ℝ) * (8 * Real.log N^3) := by
          refine mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = (N:ℝ)^(0.95 - 1/11:ℝ) * (64 * Real.log N) * Real.log N^2 := by ring
      _ ≤ (N:ℝ)^(0.95 - 1/11:ℝ) * ((N:ℝ)^(1/20:ℝ) * Real.log N^2) := h64
      _ = ((N:ℝ)^(0.95 - 1/11:ℝ) * (N:ℝ)^(1/20:ℝ)) * Real.log N^2 := by ring
      _ = (N:ℝ)^(10/11:ℝ) * Real.log N^2 := by rw [hpow2]
  calc (∑ d ∈ Ds, ∑ e ∈ E.filter (fun e => ¬ Nat.Coprime e d),
        |li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)| /
          (Nat.totient d : ℝ))
      ≤ ∑ d ∈ Ds, ∑ e ∈ E.filter (fun e => ¬ Nat.Coprime e d),
          (2 * (N:ℝ)^(0.95:ℝ) / e) / (Nat.totient d : ℝ) := hstep1
    _ = ∑ e ∈ E, ∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d),
          (2 * (N:ℝ)^(0.95:ℝ) / e) / (Nat.totient d : ℝ) := hstep2
    _ = ∑ e ∈ E, (2 * (N:ℝ)^(0.95:ℝ) / e) *
          (∑ d ∈ Ds.filter (fun d => ¬ Nat.Coprime e d), ((Nat.totient d : ℝ))⁻¹) := hstep3
    _ ≤ ∑ e ∈ E, (2 * (N:ℝ)^(0.95:ℝ) / e) *
          (2 * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2)) := hstep4
    _ = (2 * (N:ℝ)^(0.95:ℝ)) * (2 * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2)) *
          (∑ e ∈ E, (1:ℝ)/e) := hstep5
    _ ≤ (2 * (N:ℝ)^(0.95:ℝ)) * (2 * ((2 / (N:ℝ)^(1/11:ℝ)) * (1 + Real.log N)^2)) *
          (1 + Real.log N) := hstep6
    _ ≤ 8 * (N:ℝ)^(0.95:ℝ) * ((N:ℝ)^(1/11:ℝ))⁻¹ * (1 + Real.log N)^3 := hstep7
    _ ≤ (N:ℝ)^(10/11:ℝ) * Real.log N^2 := hfinal
    _ = 1 * ((N:ℝ)^(10/11:ℝ) * Real.log N^2) := by ring

private lemma e_lt_two_thirds_S3 (N : ℕ) (hN : 2 ^ 20 ≤ N) (e : ℕ) (he : e ∈ caiE118Two N) :
    (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  simp only [caiE118Two, Finset.mem_filter] at he
  rcases he with ⟨_, p1, _, p2, _, hp1, hp2, heq, _, hp1lt, _, hp2ub, _⟩
  have hp1pos : 0 < p1 := hp1.pos
  have hepos : 0 < e := by
    rw [heq]
    exact Nat.mul_pos hp1pos hp2.pos
  have hNnat : (1 : ℕ) ≤ N := le_trans (by norm_num : 1 ≤ 2 ^ 20) hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNnat
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp1R : (0 : ℝ) < p1 := by exact_mod_cast hp1pos
  have h2pow : (2 : ℝ) ^ (20 : ℝ) ≤ (N : ℝ) := by
    simp only [Real.rpow_ofNat]
    norm_cast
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
  exact heN

/-- For N at least 2^20, three times N^0.95 is at most 2 N. -/
private lemma three_rpow_le_S3 (N : ℕ) (hN : 2 ^ 20 ≤ N) :
    3 * (N : ℝ) ^ (0.95 : ℝ) ≤ 2 * (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h2pow : (2 : ℝ) ^ (20 : ℝ) ≤ (N : ℝ) := by
    simp only [Real.rpow_ofNat]
    norm_cast
  have h120eq : ((2 : ℝ) ^ (20 : ℝ)) ^ (1 / 20 : ℝ) = 2 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (20 : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one]
  have h120 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← h120eq]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2pow (by norm_num)
  have hsplit : (N : ℝ) = (N : ℝ) ^ (0.95 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by
    rw [← Real.rpow_add hNpos, show (0.95 : ℝ) + 1 / 20 = 1 by norm_num, Real.rpow_one]
  have hp : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg hNpos.le _
  have : 2 * (N : ℝ) ^ (0.95 : ℝ) ≤ N := by
    calc 2 * (N : ℝ) ^ (0.95 : ℝ) ≤ (N : ℝ) ^ (0.95 : ℝ) * (N : ℝ) ^ (1 / 20 : ℝ) := by
          nlinarith
      _ = N := hsplit.symm
  linarith

/-- Cai 2002 page 603, display 4.10, the term R2 for a fixed modulus d: for d coprime
to N, the pairs e p with p a prime divisor of N, N - N^0.95 < e p < N and d dividing N - e p
have N - e p a positive multiple of d p below N^0.95, and p exceeds N^1/3 over 2 since
e is below N^2/3; so each prime divisor p of N contributes at most 2 N^2/3 over d pairs.
Proved. -/
private lemma leaf118TwoR_R3_perd_prime :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ d : ℕ, 1 ≤ d → Nat.Coprime d N →
      ((((caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) ≤
        (N.primeFactors.card : ℝ) * (2 * (N : ℝ) ^ (2 / 3 : ℝ) / d) := by
  classical
  refine ⟨2 ^ 20, fun N hN d hd hcop => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h3 := three_rpow_le_S3 N hN
  set X := (N : ℝ) ^ (0.95 : ℝ) with hX
  set A := (N : ℝ) ^ (2 / 3 : ℝ) with hA
  set K := ⌊X⌋₊ with hK
  set P : Finset ℕ := N.primeFactors.filter (fun p : ℕ => X ≤ 2 * A * (p : ℝ)) with hP
  set S := (caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2) with hS
  have hsub : S ⊆ P.biUnion (fun p : ℕ => ((Finset.Ioc 0 K).filter (fun m : ℕ => d * p ∣ m)).image
      (fun m : ℕ => ((N - m) / p, p))) := by
    intro b hb
    obtain ⟨e, p⟩ := b
    rw [hS, Finset.mem_filter, Finset.mem_product] at hb
    obtain ⟨⟨he, _⟩, hp, hnc, hlow, hlt, hdvd⟩ := hb
    simp only at he hp hnc hlow hlt hdvd
    have hpN : p ∣ N := by
      by_contra h
      exact hnc ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have heA := e_lt_two_thirds_S3 N hN e he
    have hle : e * p ≤ N := hlt.le
    have hcast : ((N - e * p : ℕ) : ℝ) = (N : ℝ) - ((e * p : ℕ) : ℝ) := Nat.cast_sub hle
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [hP, Finset.mem_filter, Nat.mem_primeFactors]
      refine ⟨⟨hp, hpN, by omega⟩, ?_⟩
      have h1 : ((e * p : ℕ) : ℝ) = (e : ℝ) * p := by push_cast; ring
      have h2 : (e : ℝ) * p < A * p := mul_lt_mul_of_pos_right heA hpR
      rw [h1] at hlow
      linarith
    · rw [Finset.mem_image]
      refine ⟨N - e * p, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · apply Nat.le_floor
          rw [hcast]
          linarith
        · have hcp : Nat.Coprime d p := Nat.Coprime.coprime_dvd_right hpN hcop
          exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcp hdvd
            (Nat.dvd_sub hpN (dvd_mul_left p e))
      · have : N - (N - e * p) = e * p := Nat.sub_sub_self hle
        rw [this, Nat.mul_div_cancel e hp.pos]
  have hcard : (S.card : ℝ) ≤ ∑ p ∈ P, (((K / (d * p) : ℕ)) : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := P) (t := fun p : ℕ => ((Finset.Ioc 0 K).filter
      (fun m : ℕ => d * p ∣ m)).image (fun m : ℕ => ((N - m) / p, p)))
    have h3 : ∑ p ∈ P, (((Finset.Ioc 0 K).filter (fun m => d * p ∣ m)).image
        (fun m => ((N - m) / p, p))).card ≤ ∑ p ∈ P, K / (d * p) := by
      apply Finset.sum_le_sum
      intro p _
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      exact Finset.card_image_le
    have h4 := le_trans h1 (le_trans h2 h3)
    exact_mod_cast h4
  refine le_trans hcard ?_
  have hterm : ∀ p ∈ P, ((K / (d * p) : ℕ) : ℝ) ≤ 2 * A / d := by
    intro p hp
    rw [hP, Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, _, _⟩, hXp⟩ := hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hX0 : 0 ≤ X := Real.rpow_nonneg hNpos.le _
    have hKX : (K : ℝ) ≤ X := Nat.floor_le hX0
    calc ((K / (d * p) : ℕ) : ℝ) ≤ (K : ℝ) / ((d * p : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ X / ((d : ℝ) * p) := by
          push_cast
          exact div_le_div_of_nonneg_right hKX (by positivity)
      _ ≤ 2 * A / d := by
          rw [div_le_div_iff₀ (by positivity) hdR]
          nlinarith
  calc ∑ p ∈ P, (((K / (d * p) : ℕ)) : ℝ) ≤ ∑ _p ∈ P, 2 * A / d := Finset.sum_le_sum hterm
    _ = (P.card : ℝ) * (2 * A / d) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N.primeFactors.card : ℝ) * (2 * A / d) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast Finset.card_filter_le _ _
        · positivity

/-- The number of distinct prime factors of N is at most 2 log N, for N at least 1. -/
private lemma card_primeFactors_le_two_log_S3 (N : ℕ) (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log N := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    have := Finset.pow_card_le_prod N.primeFactors (fun p => p) 2
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    simpa using this
  have h2 : ∏ p ∈ N.primeFactors, p ≤ N :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have h3 : ((2 : ℝ) ^ N.primeFactors.card) ≤ N := by exact_mod_cast le_trans h1 h2
  have h4 : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h3
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hc : (0 : ℝ) ≤ N.primeFactors.card := Nat.cast_nonneg _
  nlinarith

/-- The per modulus bound: from leaf118TwoR_R3_perd_prime and the bound on the number of
prime factors. -/
private lemma leaf118TwoR_R3_perd :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ d : ℕ, 1 ≤ d → Nat.Coprime d N →
      ((((caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) ≤
        4 * Real.log N * (N : ℝ) ^ (2 / 3 : ℝ) / d := by
  obtain ⟨N0, h0⟩ := leaf118TwoR_R3_perd_prime
  refine ⟨max N0 1, fun N hN d hd hcop => ?_⟩
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  refine le_trans (h0 N hN0 d hd hcop) ?_
  have hw := card_primeFactors_le_two_log_S3 N hN1
  have hq : 0 ≤ 2 * (N : ℝ) ^ (2 / 3 : ℝ) / d :=
    div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Nat.cast_nonneg _)
  calc (N.primeFactors.card : ℝ) * (2 * (N : ℝ) ^ (2 / 3 : ℝ) / d)
      ≤ 2 * Real.log N * (2 * (N : ℝ) ^ (2 / 3 : ℝ) / d) := mul_le_mul_of_nonneg_right hw hq
    _ = 4 * Real.log N * (N : ℝ) ^ (2 / 3 : ℝ) / d := by ring

/-- The harmonic sum over 1 to n is at most 1 plus log n, in real form. -/
private lemma sum_Icc_inv_le_one_add_log_S3 (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / d ≤ 1 + Real.log n :=
  sum_Icc_one_inv_le_log n

/-- Page 603, display 4.10: the LEAF `leaf118TwoR_R3`, transplanted verbatim from the in-tree
proved sibling `Split118SieveTwoR3.lean` (which imports this file, so it cannot be imported here;
its proof is inlined instead), with the harmonic bound `sum_Icc_one_inv_le_log` of this file in
place of the sibling's `sum_Icc_inv_le_one_add_log_S3`. -/
theorem leaf118TwoR_R3 (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        ((((caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2)).card : ℕ) : ℝ)) ≤
        K * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
  obtain ⟨N0, h0⟩ := leaf118TwoR_R3_perd
  refine ⟨8, max N0 3, fun N _ hN => ?_⟩
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set L := Real.log N with hL
  set A := (N : ℝ) ^ (2 / 3 : ℝ) with hA
  set M := ⌊caiD118Two N 0.95 B⌋₊ with hM
  have hApos : 0 ≤ A := Real.rpow_nonneg (by linarith) _
  have hc : 0 ≤ 4 * L * A := by positivity
  have step1 := Finset.sum_le_sum (s := (Finset.Icc 1 M).filter
      (fun d => Squarefree d ∧ Nat.Coprime d N))
    (fun d hd => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      exact h0 N hN0 d hd.1.1 hd.2.2)
  refine le_trans step1 ?_
  have step2 : ∑ d ∈ (Finset.Icc 1 M).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
      4 * L * A / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 M, 4 * L * A / (d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun d _ _ => div_nonneg hc (Nat.cast_nonneg _))
  refine le_trans step2 ?_
  have step3 : ∑ d ∈ Finset.Icc 1 M, 4 * L * A / (d : ℝ) =
      4 * L * A * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / d := by
    rw [Finset.mul_sum]
    congr 1
    ext d
    ring
  rw [step3]
  have hH := sum_Icc_inv_le_one_add_log_S3 M
  have hDle : caiD118Two N 0.95 B ≤ N := by
    unfold caiD118Two
    have hB1 : 1 ≤ Real.log N ^ B := Real.one_le_rpow hlog1 hB.le
    have hpow : (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((0.95 : ℝ) - 1 / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = N := Real.rpow_one _
    exact le_trans (div_le_self (Real.rpow_nonneg (by linarith) _) hB1) hpow
  have hMN : M ≤ N := Nat.floor_le_of_le hDle
  have hlogM : Real.log M ≤ L := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h]; simp; linarith
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hMN)
  have hAB : A ≤ (N : ℝ) ^ (10 / 11 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hsum : ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / d ≤ 2 * L := by linarith
  calc 4 * L * A * ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / d ≤ 4 * L * A * (2 * L) :=
        mul_le_mul_of_nonneg_left hsum hc
    _ = 8 * (A * L ^ 2) := by ring
    _ ≤ 8 * ((N : ℝ) ^ (10 / 11 : ℝ) * L ^ 2) := by
        have : 0 ≤ L ^ 2 := sq_nonneg _
        nlinarith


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
