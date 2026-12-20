/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma34MoebiusOpen
import LeanLab.KumchevLiu2007.InteriorHalvesAux

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD
open scoped BigOperators ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- P0088 page 15 display 52. The prime divisors in one dyadic block between the two cutoffs. -/
noncomputable def cofactorPrimes (z Z M : ℝ) (n : ℕ) : Finset ℕ :=
  ((Finset.range (n + 1)).filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧
    (p : ℝ) < Z ∧ p ∣ n)).filter (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M)

/-- P0088 page 11 display 42 and page 15 display 52. One dyadic block of the
Möbius sum over divisors of the cofactor. -/
noncomputable def cofactorMoebiusWeight (z Z M D : ℝ) (n : ℕ) : ℂ :=
  ∑ p ∈ cofactorPrimes z Z M n,
    ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ =>
        ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < z)).filter
      (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ)

/-- P0088 page 10 Lemmas 3.1 and 3.2, with a finite set of products.
This is the interval mean square of a weighted quadratic sum. -/
noncomputable def quadraticEnergy (S : Finset ℕ) (H α a b : ℝ) (c : ℕ → ℂ) : ℝ :=
  ∫ t in a..b,
    ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      c n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2

/-- P0088 page 7 hypothesis A2.3. The interval mean square of the weighted
quadratic sum with the window of page 2 display 5. -/
noncomputable def cofactorEnergy (Y H α a b : ℝ) (c : ℕ → ℂ) : ℝ :=
  quadraticEnergy (squareWindow Y) H α a b c

/-- P0088 page 11 display 42. Partition the Möbius expansion into dyadic
divisor blocks. The upper bound for n also bounds every cofactor divisor. -/
theorem cofactorWeight_eq_sum_dyadic (z Z M : ℝ) (J n : ℕ) (hn : n < 2 ^ J) :
    (∑ p ∈ cofactorPrimes z Z M n, roughWeight z (n / p)) =
      ∑ j ∈ Finset.range J, cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j) n := by
  simp only [cofactorMoebiusWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hmem := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  have hp' := hmem.2.1
  have hpn := hmem.2.2.2.2
  have hn0 : 0 < n := by
    have hp2 := hp'.two_le
    have hp_le := Finset.mem_range.mp hmem.1
    omega
  have hk : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn0 hpn) hp'.pos
  rw [roughWeight_eq_moebius_sum z (n / p) hk]
  refine dyadic_partition _ J _ fun d hd => ?_
  have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
  exact ⟨(Nat.pos_of_dvd_of_pos hdvd hk).ne',
    lt_of_le_of_lt ((Nat.le_of_dvd hk hdvd).trans (Nat.div_le_self _ _)) hn⟩

/-- P0088 page 11 display 42. All relevant natural indices fit in at most
three times log X dyadic blocks. -/
theorem cofactor_dyadic_count {X : ℝ} (hX : 3 ≤ X) :
    ∃ J : ℕ, X < (2 : ℝ) ^ J ∧ (J : ℝ) ≤ 3 * Real.log X := by
  have hX1 : 1 < X := by linarith
  have hL : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith : 0 < X)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨⌊Real.logb 2 X⌋₊ + 1, ?_, ?_⟩
  · have hfloor : Real.logb 2 X < ((⌊Real.logb 2 X⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hfloor
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h
  · push_cast
    have hfloor := Nat.floor_le (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hX1.le)
    have hlog : Real.logb 2 X ≤ 2 * Real.log X := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      nlinarith [Real.log_two_gt_d9]
    linarith

/-- P0088 page 11 display 42. The square of the number of divisor blocks
costs two powers of log X. -/
theorem cofactorEnergy_of_dyadic {X Y H α a b A C z Z M : ℝ}
    (hX : 3 ≤ X) (hY : Y ≤ X) (hab : a ≤ b) (hC : 0 ≤ C)
    (hblock : ∀ j : ℕ,
      cofactorEnergy Y H α a b (cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j)) ≤
        C * H ^ 2 / Real.log X ^ (A + 2)) :
    cofactorEnergy Y H α a b (fun n => ∑ p ∈ cofactorPrimes z Z M n, roughWeight z (n / p)) ≤
      (9 * C) * H ^ 2 / Real.log X ^ A := by
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  obtain ⟨J, hJ, hJL⟩ := cofactor_dyadic_count hX
  have hnJ : ∀ n ∈ squareWindow Y, n < 2 ^ J := by
    intro n hn
    have hnY := ((Finset.mem_filter.mp hn).2).2
    have hs : Real.sqrt Y ≤ X := by
      apply (Real.sqrt_le_left (by linarith : 0 ≤ X)).2
      nlinarith
    have hn' : (n : ℝ) < (2 : ℝ) ^ J := hnY.trans (hs.trans_lt hJ)
    exact_mod_cast hn'
  unfold cofactorEnergy quadraticEnergy at hblock ⊢
  have hsum : ∀ t : ℝ, (∑ n ∈ (squareWindow Y).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      (∑ p ∈ cofactorPrimes z Z M n, roughWeight z (n / p)) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) =
    ∑ n ∈ (squareWindow Y).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      (∑ j ∈ Finset.range J, cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j) n) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
    intro t
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [cofactorWeight_eq_sum_dyadic z Z M J n (hnJ n (Finset.mem_filter.mp hn).1)]
  simp only [hsum]
  refine (dyadic_mean_square_le (squareWindow Y) J
    (fun j => cofactorMoebiusWeight z Z M ((2 : ℝ) ^ j))
    (fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H a b (C * H ^ 2 / Real.log X ^ (A + 2)) hab (fun j _ => hblock j)).trans ?_
  have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL _
  have hpow : Real.log X ^ (A + 2) = Real.log X ^ A * Real.log X ^ 2 := by
    rw [Real.rpow_add hL, Real.rpow_two]
  rw [hpow]
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hsq : (J : ℝ) ^ 2 ≤ 9 * Real.log X ^ 2 := by nlinarith
  calc
    _ ≤ (9 * Real.log X ^ 2) * (C * H ^ 2 / (Real.log X ^ A * Real.log X ^ 2)) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = (9 * C) * H ^ 2 / Real.log X ^ A := by field_simp

/-- P0088 page 11 Case 1. Sum the type I bound over dyadic blocks of the
convolution variable. The squared dyadic count costs two logarithmic powers. -/
theorem cofactor_typeI_clipped_start {tEnd : ℝ} {X Y H α U E : ℝ} (c : ℕ → ℂ)
    (hX : 3 ≤ X) (hYX : Y ≤ X) (hab : Y / 4 ≤ tEnd) (hE : 0 ≤ E)
    (hsupp : ∀ n : ℕ, c n ≠ 0 → (n : ℝ) < U)
    (hI : ∀ R : ℝ, 1 ≤ R → R ≤ U →
      cofactorEnergy Y H α (Y / 4) tEnd
        (fun n => ∑ d ∈ n.divisors.filter (fun d : ℕ => R ≤ (d : ℝ) ∧ (d : ℝ) < 2 * R), c d)
        ≤ E) :
    cofactorEnergy Y H α (Y / 4) tEnd (fun n => ∑ d ∈ n.divisors, c d) ≤
      9 * Real.log X ^ 2 * E := by
  let w (j n : ℕ) := ∑ d ∈ n.divisors.filter
    (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j), c d
  obtain ⟨J, hJ, hJL⟩ := cofactor_dyadic_count hX
  have hs : Real.sqrt Y ≤ X := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  have hw (n : ℕ) (hn : n ∈ squareWindow Y) :
      (∑ d ∈ n.divisors, c d) = ∑ j ∈ Finset.range J, w j n := by
    have hn' : (n : ℝ) < (2 : ℝ) ^ J := ((Finset.mem_filter.mp hn).2.2).trans (hs.trans_lt hJ)
    have hnN : n < 2 ^ J := by exact_mod_cast hn'
    refine dyadic_partition _ J _ fun d hd => ?_
    obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
    exact ⟨ne_zero_of_dvd_ne_zero hn0 hdvd, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd).trans_lt hnN⟩
  have hpiece (j : ℕ) : cofactorEnergy Y H α (Y / 4) tEnd (w j) ≤ E := by
    by_cases hj : (2 : ℝ) ^ j ≤ U
    · exact hI _ (one_le_pow₀ (by norm_num)) hj
    · have hzero (n : ℕ) : w j n = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        by_contra h
        exact hj (((Finset.mem_filter.mp hd).2.1.trans_lt (hsupp d h)).le)
      simpa only [cofactorEnergy, quadraticEnergy, hzero, zero_mul, Finset.sum_const_zero,
        norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by norm_num), intervalIntegral.integral_zero] using hE
  have heq : cofactorEnergy Y H α (Y / 4) tEnd (fun n => ∑ d ∈ n.divisors, c d) =
      cofactorEnergy Y H α (Y / 4) tEnd (fun n => ∑ j ∈ Finset.range J, w j n) := by
    unfold cofactorEnergy quadraticEnergy
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only
    rw [hw n (Finset.mem_filter.mp hn).1]
  rw [heq]
  refine (dyadic_mean_square_le (squareWindow Y) J w
    (fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (Y / 4) tEnd E hab (fun j _ => hpiece j)).trans ?_
  have hpos : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hsq := pow_le_pow_left₀ hpos hJL 2
  apply mul_le_mul_of_nonneg_right _ hE
  linarith [show (3 * Real.log X) ^ 2 = 9 * Real.log X ^ 2 by ring]

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SplitB

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Proved. Case 1 of the proof of Lemma 3.4, P0088 page 11: the double sum over
p and over d dividing m/p equals the sum over r dividing m of the convolution
b_r = sum over pd = r of the prime indicator times mu(d), for m positive.
Here Z plays z1 and W the upper cut of p. -/
theorem leaf_case1_convolution (Z W M : ℝ) (j m : ℕ) (hm : 0 < m) :
    (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        Z ≤ (p : ℝ) ∧ (p : ℝ) < W ∧ p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
        (r : ℝ) < Z)).filter
        (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
    ∑ r ∈ m.divisors, ∑ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧
        Z ≤ (p : ℝ) ∧ (p : ℝ) < W ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      (if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < Z) ∧
          (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius (r / p) : ℤ) : ℂ) else 0) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  rw [Finset.sum_comm' (s := m.divisors) (t' := m.divisors.filter (fun p : ℕ => p.Prime ∧
        Z ≤ (p : ℝ) ∧ (p : ℝ) < W ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M))
      (s' := fun p => m.divisors.filter (fun r => p ∣ r))]
  · have hset : ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        Z ≤ (p : ℝ) ∧ (p : ℝ) < W ∧ p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M) =
        m.divisors.filter (fun p : ℕ => p.Prime ∧
        Z ≤ (p : ℝ) ∧ (p : ℝ) < W ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, h1, h2, h3, h4⟩, h5, h6⟩
        exact ⟨⟨h4, hm0⟩, h1, h2, h3, h5, h6⟩
      · rintro ⟨⟨h4, _⟩, h1, h2, h3, h5, h6⟩
        exact ⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm h4), h1, h2, h3, h4⟩, h5, h6⟩
    rw [hset]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_filter.mp hp
    have hpm := (Nat.mem_divisors.mp hp'.1).1
    have hp0 : 0 < p := hp'.2.1.pos
    rw [Finset.filter_filter, Finset.sum_filter]
    symm
    refine Finset.sum_nbij' (fun r => r / p) (fun d => p * d) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Nat.mem_divisors] at hr ⊢
      exact ⟨Nat.div_dvd_div hr.2 hr.1.1, (Nat.div_pos (Nat.le_of_dvd hm hpm) hp0).ne'⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      refine ⟨⟨?_, hm0⟩, dvd_mul_right p d⟩
      rw [← Nat.mul_div_cancel' hpm]
      exact Nat.mul_dvd_mul_left p hd.1
    · intro r hr
      simp only [Finset.mem_filter, Nat.mem_divisors] at hr
      exact Nat.mul_div_cancel' hr.2
    · intro d _
      exact Nat.mul_div_cancel_left d hp0
    · intro r _
      rfl
  · intro r p
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hrm, _⟩, ⟨hpr, hr0⟩, hP⟩
      exact ⟨⟨⟨hrm, hm0⟩, hpr⟩, ⟨hpr.trans hrm, hm0⟩, hP⟩
    · rintro ⟨⟨⟨hrm, _⟩, hpr⟩, _, hP⟩
      exact ⟨⟨hrm, hm0⟩, ⟨hpr, fun h => hm0 (Nat.eq_zero_of_zero_dvd (h ▸ hrm))⟩, hP⟩

/-- Proved. Case 1 of the proof of Lemma 3.4, P0088 page 11: the convolution
b_r has |b_r| at most tau(r), and b_r nonzero forces 1 at most r and
r = pd below W 2^(j+1), as p is below W and d below 2^(j+1). -/
theorem leaf_case1_conv_bound (Z W M : ℝ) (j r : ℕ) :
    ‖∑ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧
        Z ≤ (p : ℝ) ∧ (p : ℝ) < W ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      (if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < Z) ∧
          (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius (r / p) : ℤ) : ℂ) else 0)‖ ≤
      (r.divisors.card : ℝ) ∧
    ((∑ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧
        Z ≤ (p : ℝ) ∧ (p : ℝ) < W ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      (if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < Z) ∧
          (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius (r / p) : ℤ) : ℂ) else 0)) ≠ 0 →
      1 ≤ r ∧ (r : ℝ) < W * (2 * 2 ^ j)) := by
  constructor
  · refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧
        Z ≤ (p : ℝ) ∧ (p : ℝ) < W ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        ‖(if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < Z) ∧
          (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius (r / p) : ℤ) : ℂ) else 0)‖ ≤ 1 := by
      intro p _
      split_ifs
      · rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      · simp
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_filter_le _ _
  · intro hne
    obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hp' := Finset.mem_filter.mp hp
    have hpr := Nat.mem_divisors.mp hp'.1
    have hc : (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < Z) ∧
          (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j := by
      by_contra hc
      exact hpne (if_neg hc)
    have hr0 : 0 < r := Nat.pos_of_ne_zero hpr.2
    refine ⟨hr0, ?_⟩
    have hrr : r = p * (r / p) := (Nat.mul_div_cancel' hpr.1).symm
    have : (r : ℝ) = (p : ℝ) * ((r / p : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← hrr]
    rw [this]
    exact mul_lt_mul'' hp'.2.2.2.1 hc.2.2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end LeanLab.KumchevLiu2007.Eq33RouteD.SplitB

namespace LeanLab.KumchevLiu2007.SecondDyadicInterior1122

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- PROVED. The change of variables n = m k of pages 10 and 11 with two
coefficients. -/
theorem reindex2 (R : Finset ℕ) (N : ℕ) (am bk g : ℕ → ℂ) (P : ℕ → Prop)
    (hR : ∀ r ∈ R, r ≠ 0) (hP : ∀ n, P n → n ≠ 0 ∧ n ≤ N) :
    ∑ r ∈ R, ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => P (r * k)),
        am r * bk k * g (r * k) =
      ∑ n ∈ (Finset.range (N + 1)).filter P,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => d ∈ R), am d * bk (n / d)) * g n := by
  have hin : ∀ r ∈ R, ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => P (r * k)),
      am r * bk k * g (r * k) =
      ∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => P n ∧ r ∣ n),
        am r * bk (n / r) * g n := by
    intro r hr
    have hr0 : 0 < r := Nat.pos_of_ne_zero (hR r hr)
    refine Finset.sum_nbij' (fun k => r * k) (fun n => n / r) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨_, hPk⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP _ hPk).2),
        hPk, dvd_mul_right r k⟩
    · intro n hn
      obtain ⟨hnr, hPn, hdvd⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · exact lt_of_le_of_lt (Nat.div_le_self n r) (Finset.mem_range.mp hnr)
      · show P (r * (n / r))
        rw [Nat.mul_div_cancel' hdvd]
        exact hPn
    · intro k _
      exact Nat.mul_div_cancel_left k hr0
    · intro n hn
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2.2
    · intro k _
      simp only [Nat.mul_div_cancel_left k hr0]
  rw [Finset.sum_congr rfl hin]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_comm' fun r n => ?_
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨hr, hn, hPn, hd⟩
    exact ⟨⟨⟨hd, (hP n hPn).1⟩, hr⟩, hn, hPn⟩
  · rintro ⟨⟨⟨hd, _⟩, hr⟩, hn, hPn⟩
    exact ⟨hr, hn, hPn, hd⟩


end LeanLab.KumchevLiu2007.SecondDyadicInterior1122
