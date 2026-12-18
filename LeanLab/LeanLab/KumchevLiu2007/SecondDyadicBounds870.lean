import LeanLab.KumchevLiu2007.SecondDyadicEdgeCore870
import LeanLab.KumchevLiu2007.TypeOneSquareWindowWeighted788
import LeanLab.KumchevLiu2007.TypeTwoSquareWindow788
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.SPLIT_block_prime_cofactor_dyadic

/-!
Kumchev and Liu, pages 10 to 12 and page 15.
The Type I and Type II bounds and the coefficients for the three dyadic cases.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.SecondDyadicInterior1122

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- The coefficient of d in Case 2: mu of d when every prime factor of d is below z1. -/
noncomputable def amC (z1 : ℝ) (d : ℕ) : ℂ :=
  if (∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < z1) then ((ArithmeticFunction.moebius d : ℤ) : ℂ)
  else 0

/-- The block prime set of display 52 for k. -/
noncomputable def primeSet (z1 z0 M : ℝ) (k : ℕ) : Finset ℕ :=
  ((Finset.range (k + 1)).filter (fun p : ℕ => p.Prime ∧
    z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ k)).filter
    (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M)

/-- The coefficient of k in Case 2: the number of primes of the block dividing k. -/
noncomputable def bkC (z1 z0 M : ℝ) (k : ℕ) : ℂ := ((primeSet z1 z0 M k).card : ℂ)

/-- PROVED. amC is at most tau to the power one. -/
theorem amC_bound (z1 : ℝ) (m : ℕ) (hm : m ≠ 0) :
    ‖amC z1 m‖ ≤ (m.divisors.card : ℝ) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  have h1 : (1 : ℝ) ≤ m.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
  unfold amC
  split_ifs
  · refine le_trans ?_ h1
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

/-- PROVED. bkC is at most tau to the power one: the block primes dividing k are
divisors of k. -/
theorem bkC_bound (z1 z0 M : ℝ) (k : ℕ) (hk : k ≠ 0) :
    ‖bkC z1 z0 M k‖ ≤ (k.divisors.card : ℝ) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  unfold bkC
  rw [Complex.norm_natCast]
  exact_mod_cast Finset.card_le_card (fun p hp => by
    obtain ⟨hp1, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, -, -, -, hpk⟩ := Finset.mem_filter.mp hp1
    exact Nat.mem_divisors.mpr ⟨hpk, hk⟩)

/-- PROVED. P0088 page 11, Case 2: the block coefficient of display 52 is the
convolution of amC on the block D and bkC. -/
theorem coeff_eq (z1 z0 M D : ℝ) (n : ℕ) (hn : n ≠ 0) :
    (∑ p ∈ ((Finset.range (n + 1)).filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ n)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
          (r : ℝ) < z1)).filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
    ∑ d ∈ n.divisors.filter (fun d : ℕ => d ∈ (Finset.range (⌊2 * D⌋₊ + 1)).filter
        (fun m : ℕ => D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * D)),
      amC z1 d * bkC z1 z0 M (n / d) := by
  have e1 : ∀ d : ℕ, amC z1 d * bkC z1 z0 M (n / d) =
      if (∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < z1) then
        ∑ _p ∈ primeSet z1 z0 M (n / d), ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
    intro d
    unfold amC bkC
    split_ifs
    · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · rw [zero_mul]
  simp_rw [e1]
  rw [← Finset.sum_filter]
  refine Finset.sum_comm' fun p d => ?_
  unfold primeSet
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  constructor
  · rintro ⟨⟨⟨hpn1, hpr, hz1, hz0, hpn⟩, hM1, hM2⟩, ⟨⟨hd, hnp⟩, hsm⟩, hD1, hD2⟩
    have hpd : p * d ∣ n := (Nat.dvd_div_iff_mul_dvd hpn).mp hd
    have hdn : d ∣ n := dvd_trans (dvd_mul_left d p) hpd
    have hdp : d * p ∣ n := by rwa [mul_comm]
    have hpnd : p ∣ n / d := (Nat.dvd_div_iff_mul_dvd hdn).mpr hdp
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn0
    have hnd : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn0 hdn) hd0
    exact ⟨⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd hnd hpnd), hpr, hz1, hz0, hpnd⟩, hM1, hM2⟩,
      ⟨⟨⟨hdn, hn⟩, Nat.lt_succ_of_le (Nat.le_floor (by linarith)), hD1, hD2⟩, hsm⟩⟩
  · rintro ⟨⟨⟨-, hpr, hz1, hz0, hpnd⟩, hM1, hM2⟩, ⟨⟨⟨hdn, -⟩, -, hD1, hD2⟩, hsm⟩⟩
    have hdp : d * p ∣ n := (Nat.dvd_div_iff_mul_dvd hdn).mp hpnd
    have hpn : p ∣ n := dvd_trans (dvd_mul_left p d) hdp
    have hpd : p * d ∣ n := by rwa [mul_comm]
    have hd : d ∣ n / p := (Nat.dvd_div_iff_mul_dvd hpn).mpr hpd
    have hp0 : 0 < p := hpr.pos
    have hnp : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn0 hpn) hp0).ne'
    exact ⟨⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn0 hpn), hpr, hz1, hz0, hpn⟩, hM1, hM2⟩,
      ⟨⟨hd, hnp⟩, hsm⟩, hD1, hD2⟩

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


/-- The coefficient of d in Case 1: mu of d on d in the block D free of primes at
least z1. -/
noncomputable def amD (z1 D : ℝ) (d : ℕ) : ℂ :=
  if (∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < z1) ∧ (D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D) then
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0

/-- The convolution b_r of Case 1, the sum over p d = r of the block prime
indicator times amD of d. -/
noncomputable def bC (z1 z0 M D : ℝ) (r : ℕ) : ℂ :=
  ∑ p ∈ primeSet z1 z0 M r, amD z1 D (r / p)

/-- PROVED. P0088 page 11, Case 1: b_r is at most tau of r. -/
theorem bC_bound (z1 z0 M D : ℝ) (r : ℕ) (hr : r ≠ 0) :
    ‖bC z1 z0 M D r‖ ≤ (r.divisors.card : ℝ) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  unfold bC
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ p ∈ primeSet z1 z0 M r, ‖amD z1 D (r / p)‖ ≤ 1 := by
    intro p _
    unfold amD
    split_ifs
    · rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  refine (Finset.sum_le_card_nsmul _ _ 1 h1).trans ?_
  rw [nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_card (fun p hp => by
    unfold primeSet at hp
    obtain ⟨hp1, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, -, -, -, hpk⟩ := Finset.mem_filter.mp hp1
    exact Nat.mem_divisors.mpr ⟨hpk, hr⟩)

/-- PROVED. P0088 page 11, Case 1: the block coefficient of display 52 at n is the
sum over the divisors r of n of the convolution b_r. -/
theorem coeff1_eq (z1 z0 M D : ℝ) (n : ℕ) (hn : n ≠ 0) :
    (∑ p ∈ ((Finset.range (n + 1)).filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ n)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
          (r : ℝ) < z1)).filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
    ∑ r ∈ n.divisors, bC z1 z0 M D r := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have s1 : ∀ p ∈ ((Finset.range (n + 1)).filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ n)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      (∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
          (r : ℝ) < z1)).filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
      ∑ r ∈ n.divisors.filter (fun r : ℕ => p ∣ r), amD z1 D (r / p) := by
    intro p hp
    obtain ⟨hp1, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hpr, -, -, hpn⟩ := Finset.mem_filter.mp hp1
    have hp0 : 0 < p := hpr.pos
    rw [Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_nbij' (fun d => p * d) (fun r => r / p) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      have hd' := Nat.mem_divisors.mp hd
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn⟩, dvd_mul_right p d⟩
      exact (Nat.dvd_div_iff_mul_dvd hpn).mp hd'.1
    · intro r hr
      obtain ⟨hr1, hpr'⟩ := Finset.mem_filter.mp hr
      have hr1' := Nat.mem_divisors.mp hr1
      refine Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd hn0 hpn) hp0).ne'⟩
      obtain ⟨c, rfl⟩ := hpr'
      rw [Nat.mul_div_cancel_left c hp0]
      exact (Nat.dvd_div_iff_mul_dvd hpn).mpr hr1'.1
    · intro d _
      exact Nat.mul_div_cancel_left d hp0
    · intro r hr
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hr).2
    · intro d _
      simp only [Nat.mul_div_cancel_left d hp0]
      unfold amD
      rfl
  rw [Finset.sum_congr rfl s1]
  unfold bC primeSet
  refine Finset.sum_comm' fun p r => ?_
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨⟨-, hpr, hz1, hz0, hpn⟩, hM1, hM2⟩, ⟨hrn, -⟩, hpr'⟩
    have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hrn hn0
    exact ⟨⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd hr0 hpr'), hpr, hz1, hz0, hpr'⟩, hM1, hM2⟩,
      hrn, hn⟩
  · rintro ⟨⟨⟨-, hpr, hz1, hz0, hpr'⟩, hM1, hM2⟩, hrn, -⟩
    have hpn : p ∣ n := dvd_trans hpr' hrn
    exact ⟨⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn0 hpn), hpr, hz1, hz0, hpn⟩, hM1, hM2⟩,
      ⟨hrn, hn⟩, hpr'⟩


/-- PROVED. b_r vanishes outside M D at most r below 4 M D. -/
theorem bC_support (z1 z0 M D : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D) (r : ℕ)
    (h : bC z1 z0 M D r ≠ 0) : M * D ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (2 * (M * D)) := by
  unfold bC at h
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  unfold primeSet at hp
  obtain ⟨hp1, hM1, hM2⟩ := Finset.mem_filter.mp hp
  obtain ⟨-, -, -, -, hpr⟩ := Finset.mem_filter.mp hp1
  have hc : (∀ r' : ℕ, r'.Prime → r' ∣ r / p → (r' : ℝ) < z1) ∧
      (D ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * D) := by
    by_contra hc
    exact hne (by unfold amD; rw [if_neg hc])
  have hr : (r : ℝ) = (p : ℝ) * ((r / p : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hpr]
  rw [hr]
  obtain ⟨-, hD1, hD2⟩ := hc
  constructor
  · exact mul_le_mul hM1 hD1 hD (le_trans hM hM1)
  · calc (p : ℝ) * ((r / p : ℕ) : ℝ) < (2 * M) * (2 * D) :=
          mul_lt_mul'' hM2 hD2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = 2 * (2 * (M * D)) := by ring

/-- PROVED. The sum of b_r over the divisors r of n is the sum over the two dyadic
blocks M D and 2 M D. -/
theorem coeff1_split (z1 z0 M D : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D) (n : ℕ) :
    ∑ r ∈ n.divisors, bC z1 z0 M D r =
      ∑ r ∈ n.divisors.filter (fun r : ℕ => r ∈ (Finset.range (⌊2 * (M * D)⌋₊ + 1)).filter (fun m : ℕ => M * D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * (M * D))), bC z1 z0 M D r +
      ∑ r ∈ n.divisors.filter (fun r : ℕ => r ∈ (Finset.range (⌊2 * (2 * (M * D))⌋₊ + 1)).filter (fun m : ℕ => 2 * (M * D) ≤ (m : ℝ) ∧ (m : ℝ) < 2 * (2 * (M * D)))), bC z1 z0 M D r := by
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors
    (fun r : ℕ => r ∈ (Finset.range (⌊2 * (M * D)⌋₊ + 1)).filter (fun m : ℕ => M * D ≤ (m : ℝ) ∧ (m : ℝ) < 2 * (M * D)))]
  congr 1
  refine (Finset.sum_subset ?_ ?_).symm
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨hr.1, ?_⟩
    intro h
    linarith [h.2.2, hr.2.2.1]
  · intro r hr hr2
    by_contra hne
    obtain ⟨h1, h2⟩ := bC_support z1 z0 M D hM hD r hne
    simp only [Finset.mem_filter, Finset.mem_range, not_and, not_lt] at hr hr2
    obtain ⟨hrd, hr1⟩ := hr
    have hge : 2 * (M * D) ≤ (r : ℝ) := by
      by_contra hlt
      push Not at hlt
      exact absurd (hr1 (Nat.lt_succ_of_le (Nat.le_floor (by linarith))) h1) (not_le.mpr hlt)
    exact absurd h2 (not_lt.mpr (hr2 hrd (Nat.lt_succ_of_le (Nat.le_floor (by linarith))) hge))

end LeanLab.KumchevLiu2007.SecondDyadicInterior1122

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a Eq33RouteD SecondDyadicInterior1122
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.1 and page 11 display 42. The weighted Type I
bound on the full clipped window uses a local logarithmic length margin. -/
theorem type_one_weighted_square_blocks_at_margin (A : ℝ) (hA : 0 < A) :
    ∃ B0 C : ℝ, 0 < B0 ∧ 0 < C ∧ ∀ B : ℝ, B0 ≤ B →
      ∀ X Y H : ℝ, 4 ≤ Real.log X → 1 ≤ Y → Y ≤ X →
        Real.sqrt Y * Real.log X ^ (A + 15) ≤ H → H ≤ X →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ R : ℝ, 1 ≤ R → R * Real.log X ^ B ≤ 2 * Y ^ (1 / 4 : ℝ) →
        ∀ w : ℕ → ℂ, (∀ n, n ≠ 0 → ‖w n‖ ≤ (n.divisors.card : ℝ)) →
        quadraticEnergy (squareWindow Y) H α (Y / 4) Y
          (cofactorTypeIWeight R w) ≤ C * H ^ 2 / Real.log X ^ A := by
  let B0 : ℝ := 2 * A + (2 ^ (2 * 5) : ℕ) + 2
  let C : ℝ := 2 * 4 ^ (15 : ℕ) + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))
  refine ⟨B0, C + C, by dsimp [B0]; positivity, by dsimp [C]; positivity, ?_⟩
  intro B hB X Y H hLX hY hYX hHmargin hHX α q a hcop hqlo hqhi hdir R hR hRcap w hw
  let L := Real.log X
  let P := L ^ B
  let P' := L ^ (B - 1)
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hP' : 0 < P' := Real.rpow_pos_of_pos hL0 _
  have hEqP : P' * L = P := by
    dsimp only [P, P']
    calc
      L ^ (B - 1) * L = L ^ (B - 1) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = L ^ B := by rw [← Real.rpow_add hL0, sub_add_cancel]
  have hB' : 2 * A + (2 ^ (2 * 5) : ℕ) + 1 ≤ B - 1 := by
    norm_num [B0] at hB ⊢
    linarith
  have hPP' : P' ≤ P := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hH0 : 0 ≤ H := (by positivity : 0 ≤ Real.sqrt Y * L ^ (A + 15)).trans hHmargin
  have hCut : R ≤ (Y / 4) ^ (1 / 4 : ℝ) / P' := by
    apply (le_div_iff₀ hP').2
    have hMul : (R * P') * L ≤ 2 * Y ^ (1 / 4 : ℝ) := by rwa [mul_assoc, hEqP]
    have hHalf : (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        _ = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    calc
      _ ≤ 1 / 2 * Y ^ (1 / 4 : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hLX (show 0 ≤ R * P' by positivity)]
      _ ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hHalf (by positivity)
      _ = _ := by rw [show Y / 4 = (1 / 4 : ℝ) * Y by ring,
          Real.mul_rpow (show 0 ≤ (1 / 4 : ℝ) by norm_num) (show 0 ≤ Y by linarith)]
  have hq : 0 < q := by exact_mod_cast hP.trans hqlo
  have hQR : (q : ℝ) ≤ H / P' :=
    hqhi.trans (div_le_div_of_nonneg_left hH0 hP' hPP')
  have half (x : ℝ) (hx : Y / 4 ≤ x) :
      quadraticEnergy (squareWindow Y) H α x (2 * x) (cofactorTypeIWeight R w) ≤ C * H ^ 2 / L ^ A :=
    type_one_square_window_weighted_energy A (B - 1) X Y x H α R q a hA.le hB' (by linarith)
      hY hYX hx hHmargin hHX hR
      (hCut.trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (by linarith) hx (by norm_num)) hP'.le))
      hcop (hPP'.trans hqlo.le) hQR (display41_of_minor hq hqhi hdir).le w hw
  have hLeft := half (Y / 4) le_rfl
  have hRight := half (Y / 2) (by linarith)
  rw [show 2 * (Y / 4) = Y / 2 by ring] at hLeft
  rw [show 2 * (Y / 2) = Y by ring] at hRight
  let f (n : ℕ) : ℂ := cofactorTypeIWeight R w n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hLI := short_sum_sq_intervalIntegrable (squareWindow Y) f H (Y / 4) (Y / 2)
  have hRI := short_sum_sq_intervalIntegrable (squareWindow Y) f H (Y / 2) Y
  unfold quadraticEnergy at hLeft hRight ⊢
  change (∫ t in Y / 4..Y, ‖∑ n ∈ (squareWindow Y).filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H), f n‖ ^ 2) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hLI hRI]
  exact (add_le_add hLeft hRight).trans_eq (by dsimp [L]; ring)

/-- P0088 page 10 Lemma 3.1 and page 11 display 42 on the two clipped
halves. The divisor bounded convolution and the fixed cutoff constant fit
the shifted logarithmic budget on the full block. -/
theorem type_one_weighted_square_blocks (A : ℝ) (hA : 0 < A) :
    ∃ B0 C : ℝ, 0 < B0 ∧ 0 < C ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H → H ≤ X →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ R : ℝ, 1 ≤ R → R * Real.log X ^ B ≤ 2 * windowY X ε ^ (1 / 4 : ℝ) →
        ∀ w : ℕ → ℂ, (∀ n, n ≠ 0 → ‖w n‖ ≤ (n.divisors.card : ℝ)) →
        quadraticEnergy (squareWindow (windowY X ε)) H α (windowY X ε / 4) (windowY X ε)
          (cofactorTypeIWeight R w) ≤ C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_one_weighted_square_blocks_at_margin A hA
  refine ⟨B0, C, hB0, hC, ?_⟩
  intro B hB ε hε hεhi
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Eq33RouteC.log_rpow_le_eventually (A + 15 + 4 * B) (7 / 72) 1 (by norm_num) zero_lt_one)
  refine ⟨max T (Real.exp 4), ?_, ?_⟩
  · exact (by linarith [Real.add_one_le_exp (4 : ℝ)] : (2 : ℝ) ≤ Real.exp 4).trans (le_max_right _ _)
  intro X H hX hlo hHX α q a hcop hqlo hqhi hdir R hR hRcap w hw
  let Y := windowY X ε
  let L := Real.log X
  let P := L ^ B
  have hXe := (le_max_right T (Real.exp 4)).trans hX
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)).trans hXe
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hLX : 4 ≤ L := (Real.le_log_iff_exp_le hX0).2 hXe
  have hL0 : 0 < L := by linarith
  have hY : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hYX : Y ≤ X := by
    simpa only [Y, windowY, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (show 7 / 12 + ε / 2 ≤ 1 by linarith)
  have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hHmargin : Real.sqrt Y * L ^ (A + 15) ≤ H := by
    have hsY : Real.sqrt Y = X ^ (7 / 24 + ε / 4) := by
      dsimp only [Y, windowY]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
      congr 1
      ring
    have hLog : L ^ (A + 15 + 4 * B) ≤ X ^ (7 / 72 : ℝ) := by
      simpa only [L, one_mul] using hT X ((le_max_left _ _).trans hX)
    have hLP : L ^ (A + 15) * P ^ (4 : ℕ) = L ^ (A + 15 + 4 * B) := by
      dsimp only [P]
      rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_add hL0]
      congr 1
      push_cast
      ring
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at hlo
    refine ((le_div_iff₀ (pow_pos hP 4)).2 ?_).trans hlo
    rw [mul_assoc, hLP]
    calc
      _ ≤ Real.sqrt Y * X ^ (7 / 72 : ℝ) := mul_le_mul_of_nonneg_left hLog (Real.sqrt_nonneg _)
      _ = X ^ (7 / 24 + ε / 4 + 7 / 72) := by rw [hsY, Real.rpow_add hX0 (7 / 24 + ε / 4) (7 / 72)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  exact h B hB X Y H hLX hY hYX hHmargin hHX α q a hcop hqlo hqhi hdir R hR hRcap w hw

end LeanLab.KumchevLiu2007.BlockSplit628

namespace LeanLab.KumchevLiu2007.SecondDyadicCase3Split1122

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 1600000 in
private theorem case3_interior_aux (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + ε / 2) < 2 * M →
        ∀ D : ℝ, H / (Real.sqrt (windowY X ε) * Real.log X ^ B) < D →
        (∫ t in windowY X ε / 4..windowY X ε - 2 * H,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                  (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                  (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  have hA12 : 0 < A + 12 := by linarith
  obtain ⟨B2, _, t2⟩ := BlockSplit628.cofactor_typeII628 (A + 12) hA12
  let B0 : ℝ := max B2 2
  refine ⟨2 * B0, by
    have h1 : (0 : ℝ) < B0 := lt_of_lt_of_le (by norm_num) (le_max_right B2 2)
    linarith, ?_⟩
  intro B hB ε hε hε6
  have hB02 : (2 : ℝ) ≤ B0 := le_max_right B2 2
  have hb : B0 ≤ B / 2 := by linarith
  have hB2 : 2 ≤ B := by linarith
  have hε18 : ε ≤ 7 / 18 := by linarith
  have hb2 : B2 ≤ B / 2 := (le_max_left B2 2).trans hb
  obtain ⟨C2, x2, hC2, hx2, k2⟩ := t2 (B / 2) hb2
  obtain ⟨T, hT3, hbulk⟩ := BlockSplit628.cofactor_bulk_parameters B ε hB2 hε hε18
  let T1 : ℝ := Real.exp (12 * Real.log 4 + 4)
  let K2 : ℝ := 2 * (2 : ℝ) ^ (A + 12) * C2
  let K3 : ℝ := (9 * 5 ^ (8 : ℕ)) * K2
  have hK3 : 0 < K3 := by dsimp [K3, K2]; positivity
  have hmid1 : (2 : ℝ) ≤ max T1 3 := le_trans (by norm_num) (le_max_right T1 3)
  have hX0ge : (2 : ℝ) ≤ max T (max (x2 ^ 2) (max T1 3)) :=
    le_trans hmid1 (le_trans (le_max_right (x2 ^ 2) (max T1 3))
      (le_max_right T (max (x2 ^ 2) (max T1 3))))
  refine ⟨K3, max T (max (x2 ^ 2) (max T1 3)), hK3, by linarith, ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose M hM1 hMhigh hMlow D hD
  have hXT : T ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := hT3.trans hXT
  have hX0 : 0 < X := by linarith
  have hX1 : 1 < X := by linarith
  have hT1X : T1 ≤ X :=
    le_trans (le_max_left T1 3) (le_trans (le_max_right (x2 ^ 2) (max T1 3))
      (le_trans (le_max_right T (max (x2 ^ 2) (max T1 3))) hX))
  have hx2X : x2 ^ 2 ≤ X :=
    le_trans (le_max_left (x2 ^ 2) (max T1 3))
      (le_trans (le_max_right T (max (x2 ^ 2) (max T1 3))) hX)
  have hx20 : 0 ≤ x2 := by linarith
  have hx2s : x2 ≤ Real.sqrt X := (Real.le_sqrt hx20 hX0.le).2 hx2X
  obtain ⟨hH, hH4, hcut⟩ := hbulk X H hXT hlo hhi
  let Y : ℝ := windowY X ε
  let z : ℝ := Y ^ (1 / 6 + ε / 2)
  let P : ℝ := Real.log X ^ B
  let P' : ℝ := Real.log X ^ (B / 2)
  let Z : ℝ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let V : ℝ := H / (Real.sqrt Y * P)
  let EII : ℝ := K2 * H ^ 2 / Real.log X ^ (A + 12)
  have hL : 0 < Real.log X := Real.log_pos hX1
  have hexp4 : Real.exp 4 ≤ T1 := by
    dsimp only [T1]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)])
  have hL4 : 4 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 (hexp4.trans hT1X)
  have hL1 : 1 ≤ Real.log X := by linarith
  have hP'4 : 4 ≤ P' := by
    refine hL4.trans ?_
    rw [← Real.rpow_one (Real.log X)]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hP'0 : 0 < P' := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL _
  have hPmargin : 2 * P' ≤ P := by
    have hP2 : P' ^ 2 = P := by
      dsimp [P', P]
      rw [← Real.rpow_two, ← Real.rpow_mul hL.le, show (B / 2) * 2 = B by ring]
    rw [← hP2, pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) hP'0.le
  have hPP' : P' ≤ P := by linarith
  have hY1 : 1 ≤ Y := by
    dsimp only [Y, windowY]
    exact Real.one_le_rpow hX1.le (by linarith)
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hab : Y / 4 ≤ Y - H := by linarith
  have hYX : Y ≤ X := by
    dsimp only [Y, windowY]
    calc X ^ (7 / 12 + ε / 2) ≤ X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1.le (by linarith)
      _ = X := Real.rpow_one X
  have hz1 : 1 ≤ z := Real.one_le_rpow hY1 (by linarith)
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have hs : 0 < Real.sqrt Y := Real.sqrt_pos.2 hY0
  have hhcut : z * Real.sqrt Y * P ^ 2 ≤ H := hcut
  have hPz : P * z ≤ V := by
    refine (le_div_iff₀ (mul_pos hs hP0)).2 ?_
    refine le_trans (le_of_eq ?_) hhcut
    ring
  have hV1 : 1 < V := by
    have hP2 : 2 ≤ P := by linarith
    have hh : 2 * 1 ≤ P * z := mul_le_mul hP2 hz1 zero_le_one hP0.le
    linarith
  have hsH : Real.sqrt Y ≤ H := by
    have hsq : 1 ≤ P ^ 2 := one_le_pow₀ (show 1 ≤ P by linarith)
    refine le_trans ?_ hhcut
    calc Real.sqrt Y = 1 * Real.sqrt Y * 1 := by ring
      _ ≤ z * Real.sqrt Y * P ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hz1 hs.le) hsq (by positivity) (by positivity)
  have hq0 : 0 < q := by exact_mod_cast (hP0.trans hqP)
  have happ := display41_of_minor hq0 hqQ hclose
  have hEII : 0 ≤ EII := by dsimp [EII]; positivity
  have hbase (x : ℝ) (hxl : Y / 4 ≤ x) (hxu : x ≤ Y) :
      0 < x ∧ x2 ≤ x ∧ Real.sqrt x ≤ H ∧ H ≤ x ∧ Real.log X / 2 ≤ Real.log x ∧
        0 < Real.log x ^ (B / 2) ∧ Real.log x ^ (B / 2) ≤ P' ∧
        Real.log x ^ (B / 2) ≤ (q : ℝ) ∧ (q : ℝ) ≤ H / Real.log x ^ (B / 2) := by
    obtain ⟨hx, hxX, hlog1, hlog2⟩ :=
      BlockSplit628.cofactor_half_logs hX3 hT1X hε.le hε18 hxl hxu
    have hlog : 0 < Real.log x := lt_of_lt_of_le (by linarith) hlog1
    have hp : 0 < Real.log x ^ (B / 2) := Real.rpow_pos_of_pos hlog _
    have hp' : Real.log x ^ (B / 2) ≤ P' := Real.rpow_le_rpow hlog.le hlog2 (by linarith)
    have hqQ' := hqQ.trans (div_le_div_of_nonneg_left hH.le hp (hp'.trans hPP'))
    exact ⟨hx, hx2s.trans hxX, (Real.sqrt_le_sqrt hxu).trans hsH, hH4.trans hxl, hlog1, hp, hp',
      hp'.trans (hPP'.trans hqP.le), hqQ'⟩
  have hhalfII (x R : ℝ) (hxl : Y / 4 ≤ x) (hxu : x ≤ Y) (hRP : P' ≤ R) (hRV : R ≤ V)
      (c d : ℕ → ℂ) (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2)
      (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ 2) :
      BlockSplit628.quadraticEnergy (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
          c m * d (n / m)) ≤ (2 : ℝ) ^ (A + 12) * C2 * H ^ 2 / Real.log X ^ (A + 12) := by
    obtain ⟨hx, hx2x, hsh, hHx, hlog, hp0, hp', hq1, hq2⟩ := hbase x hxl hxu
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    have hR0 : 0 ≤ R := (hP'0.trans_le hRP).le
    have hr : R ≤ H / Real.sqrt x / Real.log x ^ (B / 2) := by
      rw [le_div_iff₀ hp0, le_div_iff₀ hsx]
      calc _ ≤ (R * P) * Real.sqrt Y :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hp'.trans hPP') hR0)
              (Real.sqrt_le_sqrt hxu) hsx.le (by positivity)
        _ ≤ (V * P) * Real.sqrt Y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRV hP0.le) hs.le
        _ = H := by dsimp [V]; field_simp
    exact (k2 x H hx2x hsh hHx α q a hcop hq1 hq2 happ R (hp'.trans hRP) hr c d hc hd).trans
      (BlockSplit628.cofactor_log_bound hX1 (by linarith) hC2.le hlog)
  have hTypeII (R : ℝ) (hRP : P' ≤ R) (hRV : R ≤ V) (c d : ℕ → ℂ)
      (hc : ∀ n : ℕ, ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2)
      (hd : ∀ n : ℕ, ‖d n‖ ≤ (n.divisors.card : ℝ) ^ 2) :
      BlockSplit628.cofactorEnergy Y H α (Y / 4) (Y - H)
        (fun n => ∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
          c m * d (n / m)) ≤ EII := by
    refine (BlockSplit628.cofactorEnergy_of_halves _ hY0 hH.le hH4
      (hhalfII (Y / 4) R le_rfl (by linarith) hRP hRV c d hc hd)
      (hhalfII (Y / 2) R (by linarith) (by linarith) hRP hRV c d hc hd)).trans_eq ?_
    dsimp [EII, K2]
    ring
  have hcase3 (D : ℝ) (hVD : V ≤ D) :
      BlockSplit628.cofactorEnergy Y H α (Y / 4) (Y - H) (BlockSplit628.cofactorMoebiusWeight z Z M D) ≤
        K3 * H ^ 2 / Real.log X ^ (A + 2) := by
    have hc := BlockSplit628.cofactor_large_divisor628 (α := α) (Z := Z) (M := M) hX3 hY1 hab hYX
      hz0 hV1 hVD hPz hPmargin hEII
    refine (hc ?_).trans_eq ?_
    · intro R hRP hRV c d hc0 hc hd
      have hc' (n : ℕ) : ‖c n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
        by_cases hn : n = 0
        · simp [hn, hc0]
        · have hn1 : (1 : ℝ) ≤ n.divisors.card := by
            exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
          exact (hc n).trans (by nlinarith)
      exact hTypeII R hRP.le hRV c d hc' hd
    · dsimp [EII, K3]
      rw [show A + 12 = (A + 2) + (↑(10 : ℕ) : ℝ) by norm_num; ring,
        Real.rpow_add hL, Real.rpow_natCast]
      have hn := (Real.rpow_pos_of_pos hL (A + 2)).ne'
      field_simp
  have hVD : V ≤ D := by
    have h1 : H / (Real.sqrt (windowY X ε) * Real.log X ^ B) ≤ D := hD.le
    dsimp only [V, Y, P] at h1 ⊢
    exact h1
  have hcase := hcase3 D hVD
  have hfin : K3 * H ^ 2 / Real.log X ^ (A + 2) ≤ K3 * H ^ 2 / Real.log X ^ A :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL A)
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  let F : ℝ → ℝ := fun t => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      BlockSplit628.cofactorMoebiusWeight z Z M D m *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  have hstep : (∫ t in Y / 4..Y - 2 * H, F t) ≤ ∫ t in Y / 4..Y - H, F t :=
    intervalIntegral.integral_mono_interval (le_refl (Y / 4)) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun t => sq_nonneg _)
      (short_sum_sq_intervalIntegrable _ _ _ _ _)
  have hF : (∫ t in windowY X ε / 4..windowY X ε - 2 * H,
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
              windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
              (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
              p ∣ m)).filter
              (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
            ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
      ∫ t in Y / 4..Y - 2 * H, F t := rfl
  rw [hF]
  exact hstep.trans (hcase.trans hfin)

/-- LEAF: P0088 page 12, Case 3 of the proof of Lemma 3.4 on the interior stretch
t in [Y/4, Y - 2H], D above V = H Y^(-1/2) L^(-B). Class HARD. On this stretch the
window filter is no restriction, as in Split1122KLLemma34M1.window_filter_eq, so
it is Case 3 in the general x, y form at x = Y/4 and x = Y/2 with the prime block
coefficient: the factorisation of d at the index s of page 12, the removal of
p' < p, pp'd1d2 in the block D and d1pp' at least V by Lemma 3.3, Kumchev 2006
Lemma 2.7, and Lemma 3.2 in u = mkp'd2, v = pd1. The M = 1 analogue is
Lemma34Case3General1122.case_three_of_leaves. Reduction not yet written. -/
theorem case3_interior (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε < 1 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ M : ℝ, 1 ≤ M →
        M < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) →
        windowY X ε ^ (1 / 6 + ε / 2) < 2 * M →
        ∀ D : ℝ, H / (Real.sqrt (windowY X ε) * Real.log X ^ B) < D →
        (∫ t in windowY X ε / 4..windowY X ε - 2 * H,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                windowY X ε ^ (1 / 6 + ε / 2) ≤ (p : ℝ) ∧
                (p : ℝ) < windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d →
                  (r : ℝ) < windowY X ε ^ (1 / 6 + ε / 2))).filter
                  (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
                ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  exact case3_interior_aux A hA


end LeanLab.KumchevLiu2007.SecondDyadicCase3Split1122
