import LeanLab.KumchevLiu2007.SPLIT_lemma34_second_sum_dyadic_interior_Leaves

namespace LeanLab.KumchevLiu2007.Eq33RouteD

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable


private theorem type_one_prefix_k7q2
    (A B X x H α R : ℝ) (T q : ℕ) (a : ℤ)
    (hA : 0 ≤ A) (hB : 2 * A + (2 ^ (2 * 5) : ℕ) + 1 ≤ B)
    (hLX : 2 ≤ Real.log X) (hx : 0 < x) (hH : 0 ≤ H) (hHX : H ≤ X)
    (hR : 1 ≤ R) (hRcap : R ≤ x ^ (1 / 4 : ℝ) / Real.log X ^ B)
    (hcop : IsCoprime a (q : ℤ)) (hqlo : Real.log X ^ B ≤ (q : ℝ))
    (hqhi : (q : ℝ) ≤ H / Real.log X ^ B)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (w : ℕ → ℂ) (hw : ∀ m : ℕ, ‖w m‖ ≤ (m.divisors.card : ℝ))
    (hT : T ≤ ⌊Real.sqrt (3 * x)⌋₊ + 1)
    (hlogx1 : 1 ≤ Real.log x) (hxX : x ≤ X)
    (hHbig : Real.sqrt x * Real.log X ^ (A + 15) ≤ H) :
    BlockSplit628.quadraticEnergy (Finset.range T) H α x (2 * x)
        (BlockSplit628.cofactorTypeIWeight R w) ≤
      ((2 * 4 ^ 15 : ℝ) + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))) *
        H ^ 2 / Real.log X ^ A := by
  have hlogxpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one hlogx1
  have hlogXpos : 0 < Real.log X := by linarith
  have hdiag := BlockSplit628.cofactor_typeI_diagonal_mass x R hx hlogx1 w hw
  have hNsub : (Finset.range T) ⊆ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1) := by
    intro n hn
    rw [Finset.mem_range] at hn ⊢
    omega
  have hdiagT : (∑ n ∈ Finset.range T,
      ‖BlockSplit628.cofactorTypeIWeight R w n‖ ^ 2) ≤
      (2 * 4 ^ 15 : ℝ) * Real.sqrt x * Real.log x ^ (15 : ℕ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hNsub (fun _ _ _ => sq_nonneg _)).trans hdiag
  have hdiag_le : H * ((∑ n ∈ Finset.range T,
      ‖BlockSplit628.cofactorTypeIWeight R w n‖ ^ 2)) ≤
      (2 * 4 ^ 15 : ℝ) * H ^ 2 / Real.log X ^ A := by
    have hlogxX : Real.log x ≤ Real.log X := Real.log_le_log hx hxX
    have hpow1 : Real.log x ^ (15 : ℕ) ≤ Real.log X ^ (15 : ℕ) :=
      pow_le_pow_left₀ hlogxpos.le hlogxX 15
    have hlogA : Real.log X ^ A ≤ Real.log X ^ (A + 15) := by
      rw [Real.rpow_add hlogXpos, show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      have hpos15 : 0 ≤ Real.log X ^ (15 : ℕ) := by positivity
      have h15 : 1 ≤ Real.log X ^ (15 : ℕ) := one_le_pow₀ (by linarith)
      have hA0 : 0 ≤ Real.log X ^ A := Real.rpow_nonneg hlogXpos.le A
      nlinarith
    have hmul : Real.sqrt x * (Real.log X ^ A * Real.log X ^ (15 : ℕ)) ≤
        Real.sqrt x * Real.log X ^ (A + 15) := by
      have hEq : Real.log X ^ (A + 15) = Real.log X ^ A * Real.log X ^ (15 : ℕ) := by
        rw [Real.rpow_add hlogXpos, show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      rw [← hEq]
    have hK0 : 0 ≤ (2 * 4 ^ 15 : ℝ) := by norm_num
    have hstep : H * ((2 * 4 ^ 15 : ℝ) * Real.sqrt x * Real.log x ^ (15 : ℕ)) ≤
        H * ((2 * 4 ^ 15 : ℝ) * Real.sqrt x * Real.log X ^ (15 : ℕ)) := by
      have h0 : 0 ≤ H * (2 * 4 ^ 15 : ℝ) * Real.sqrt x := by positivity
      have := mul_le_mul_of_nonneg_left hpow1 h0
      nlinarith
    have hbig : H * ((2 * 4 ^ 15 : ℝ) * Real.sqrt x * Real.log X ^ (15 : ℕ)) ≤
        H * ((2 * 4 ^ 15 : ℝ) * H / Real.log X ^ A) := by
      have h0 : 0 ≤ H * (2 * 4 ^ 15 : ℝ) := by positivity
      have hdiv : Real.sqrt x * Real.log X ^ (15 : ℕ) ≤ H / Real.log X ^ A := by
        have hLApos : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hlogXpos _
        rw [le_div_iff₀ hLApos]
        have := hmul
        have hrec : Real.sqrt x * Real.log X ^ (15 : ℕ) * Real.log X ^ A =
            Real.sqrt x * (Real.log X ^ A * Real.log X ^ (15 : ℕ)) := by ring
        rw [hrec]
        exact this.trans hHbig
      calc H * ((2 * 4 ^ 15 : ℝ) * Real.sqrt x * Real.log X ^ (15 : ℕ))
          = (H * (2 * 4 ^ 15 : ℝ)) * (Real.sqrt x * Real.log X ^ (15 : ℕ)) := by ring
        _ ≤ (H * (2 * 4 ^ 15 : ℝ)) * (H / Real.log X ^ A) :=
          mul_le_mul_of_nonneg_left hdiv h0
        _ = H * ((2 * 4 ^ 15 : ℝ) * H / Real.log X ^ A) := by ring
    have hfin : H * ((2 * 4 ^ 15 : ℝ) * H / Real.log X ^ A) ≤
        (2 * 4 ^ 15 : ℝ) * H ^ 2 / Real.log X ^ A := by
      have h1 : H * ((2 * 4 ^ 15 : ℝ) * H / Real.log X ^ A) =
          (2 * 4 ^ 15 : ℝ) * H ^ 2 / Real.log X ^ A := by ring
      rw [h1]
    exact (mul_le_mul_of_nonneg_left hdiagT hH).trans (hstep.trans (hbig.trans hfin))
  have hoff := BlockSplit628.type_one_scaled_offdiagonal_power 1 A B X x H α R T q a
    hA (by simpa only [pow_one] using hB) hLX hx hH hHX hR hRcap hcop hqlo hqhi hα w
    (fun m hm => by simpa only [pow_one] using hw m)
  have hsplit := BlockSplit628.cofactor_energy_le_offDiagonal
    (Finset.range T) H α x (2 * x) (BlockSplit628.cofactorTypeIWeight R w)
    (by linarith) hH
  have hoff_le : BlockSplit628.quadraticOffDiagonal (Finset.range T) H α x (2 * x)
      (BlockSplit628.cofactorTypeIWeight R w) ≤
      8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ)) * H ^ 2 / Real.log X ^ A :=
    (le_abs_self _).trans hoff
  have hsum := hsplit.trans (add_le_add hdiag_le hoff_le)
  have hEq : ((2 * 4 ^ 15 : ℝ) + 8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))) *
      H ^ 2 / Real.log X ^ A =
      (2 * 4 ^ 15 : ℝ) * H ^ 2 / Real.log X ^ A +
        8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ)) * H ^ 2 / Real.log X ^ A := by
    ring
  rwa [hEq]


private theorem block_small_convolution_k7q2 (z1 z0 w M : ℝ) (j m : ℕ) (hm : 0 < m) :
    (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
        (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
    ∑ r ∈ m.divisors, ∑ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      (if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < w) ∧
          (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius (r / p) : ℤ) : ℂ) else 0) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  rw [Finset.sum_comm' (s := m.divisors) (t' := m.divisors.filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M))
      (s' := fun p => m.divisors.filter (fun r => p ∣ r))]
  · have hset : ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M) =
        m.divisors.filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M) := by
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
    · intro r _; rfl
  · intro r p
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hrm, _⟩, ⟨hpr, hr0⟩, hP⟩
      exact ⟨⟨⟨hrm, hm0⟩, hpr⟩, ⟨hpr.trans hrm, hm0⟩, hP⟩
    · rintro ⟨⟨⟨hrm, _⟩, hpr⟩, _, hP⟩
      exact ⟨⟨hrm, hm0⟩, ⟨hpr, fun h => hm0 (Nat.eq_zero_of_zero_dvd (h ▸ hrm))⟩, hP⟩

private theorem block_small_bound_k7q2 (z1 z0 w M : ℝ) (j r : ℕ) :
    ‖∑ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      (if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < w) ∧
          (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius (r / p) : ℤ) : ℂ) else 0)‖ ≤
      (r.divisors.card : ℝ) ∧
    ((∑ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      (if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < w) ∧
          (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius (r / p) : ℤ) : ℂ) else 0)) ≠ 0 →
      1 ≤ r ∧ (r : ℝ) < (2 * M) * (2 * 2 ^ j)) := by
  constructor
  · refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        ‖(if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < w) ∧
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
    have hc : (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < w) ∧
          (2 : ℝ) ^ j ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * 2 ^ j := by
      by_contra hc
      exact hpne (if_neg hc)
    have hr0 : 0 < r := Nat.pos_of_ne_zero hpr.2
    refine ⟨hr0, ?_⟩
    have hrr : r = p * (r / p) := (Nat.mul_div_cancel' hpr.1).symm
    have : (r : ℝ) = (p : ℝ) * ((r / p : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← hrr]
    rw [this]
    exact mul_lt_mul'' hp'.2.2.2.2.2 hc.2.2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem block_middle_convolution_k7q2 (z1 z0 w M : ℝ) (j m : ℕ) (hm : 0 < m) :
    (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      ∑ d ∈ ((m / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
        (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
    ∑ d ∈ m.divisors,
      (if (∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w) ∧
          (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
      (((m / d).divisors.filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M)).card : ℂ) := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum, mul_one]
  rw [Finset.sum_comm' (s := m.divisors) (t' := m.divisors.filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M))
      (s' := fun p => (m / p).divisors)]
  · have hset : ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M) =
        m.divisors.filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, h1, h2, h3, h4⟩, h5, h6⟩
        exact ⟨⟨h4, hm0⟩, h1, h2, h3, h5, h6⟩
      · rintro ⟨⟨h4, _⟩, h1, h2, h3, h5, h6⟩
        exact ⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm h4), h1, h2, h3, h4⟩, h5, h6⟩
    rw [hset]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.filter_filter, Finset.sum_filter]
  · intro d p
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdm, _⟩, ⟨hpd, hd0⟩, hP⟩
      have hpm : p ∣ m := hpd.trans (Nat.div_dvd_of_dvd hdm)
      refine ⟨⟨?_, (Nat.div_pos (Nat.le_of_dvd hm hpm) (Nat.Prime.pos hP.1)).ne'⟩, ⟨hpm, hm0⟩, hP⟩
      rw [Nat.dvd_div_iff_mul_dvd hpm, mul_comm, ← Nat.dvd_div_iff_mul_dvd hdm]
      exact hpd
    · rintro ⟨⟨hdp, _⟩, ⟨hpm, _⟩, hP⟩
      have hdm : d ∣ m := hdp.trans (Nat.div_dvd_of_dvd hpm)
      have hdpos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0; simp at hdm; omega
        · exact h0
      refine ⟨⟨hdm, hm0⟩, ⟨?_, (Nat.div_pos (Nat.le_of_dvd hm hdm) hdpos).ne'⟩, hP⟩
      rw [Nat.dvd_div_iff_mul_dvd hdm, mul_comm, ← Nat.dvd_div_iff_mul_dvd hpm]
      exact hdp

private theorem block_middle_bounds_k7q2 (z1 z0 w M : ℝ) (j : ℕ) :
    (∀ d : ℕ, ‖(if (∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w) ∧
          (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0)‖ ≤ (d.divisors.card : ℝ)) ∧
    (∀ d : ℕ, (if (∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w) ∧
          (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j
        then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) ≠ 0 →
        (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j) ∧
    (∀ k : ℕ, ‖(((k.divisors.filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M)).card : ℂ))‖ ≤
        (k.divisors.card : ℝ)) := by
  refine ⟨fun d => ?_, fun d hd => ?_, fun k => ?_⟩
  · split_ifs with h
    · have hd1 : (1 : ℝ) ≤ d := le_trans (one_le_pow₀ (by norm_num)) h.2.1
      have hd0 : d ≠ 0 := by
        rintro rfl
        norm_num at hd1
      have hc : 1 ≤ d.divisors.card :=
        Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hd0)
      rw [Complex.norm_intCast]
      have h1 : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have h2 : (1 : ℝ) ≤ d.divisors.card := by exact_mod_cast hc
      linarith
    · simp
  · by_contra hc
    exact hd (if_neg (fun h => hc h.2))
  · rw [Complex.norm_natCast]
    exact_mod_cast Finset.card_filter_le _ _


private theorem quad_energy_combination_k7q2 {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (F : ι → ℕ → ℂ) (S : Finset ℕ) (H α a b E : ℝ) (hab : a ≤ b)
    (hE : ∀ i ∈ s, BlockSplit628.quadraticEnergy S H α a b (F i) ≤ E) :
    BlockSplit628.quadraticEnergy S H α a b (fun n => ∑ i ∈ s, (w i : ℂ) * F i n) ≤
      (∑ i ∈ s, |w i|) ^ 2 * E := by
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let I (t : ℝ) := S.filter
    (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H)
  let f (i : ι) (t : ℝ) : ℂ := ∑ n ∈ I t, F i n * phase n
  let U : ℝ := ∑ i ∈ s, |w i|
  have hU : 0 ≤ U := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hlinear (t : ℝ) :
      (∑ n ∈ I t, (∑ i ∈ s, (w i : ℂ) * F i n) * phase n) =
        ∑ i ∈ s, (w i : ℂ) * f i t := by
    simp only [Finset.sum_mul, mul_assoc, f, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hpt (t : ℝ) :
      ‖∑ i ∈ s, (w i : ℂ) * f i t‖ ^ 2 ≤ U * ∑ i ∈ s, |w i| * ‖f i t‖ ^ 2 := by
    have hnorm := norm_sum_le s (fun i => (w i : ℂ) * f i t)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i _ => abs_nonneg (w i)) (fun i _ => by positivity)
    intro i _
    exact le_of_eq (by ring)
  have hf : ∀ i, IntervalIntegrable (fun t => ‖f i t‖ ^ 2) volume a b :=
    fun i => short_sum_sq_intervalIntegrable _ _ _ _ _
  have hi : IntervalIntegrable (fun t => ‖∑ i ∈ s, (w i : ℂ) * f i t‖ ^ 2) volume a b := by
    simp_rw [← hlinear]
    exact short_sum_sq_intervalIntegrable _ _ _ _ _
  have hw : ∀ i, IntervalIntegrable (fun t => |w i| * ‖f i t‖ ^ 2) volume a b :=
    fun i => (hf i).const_mul _
  have hh : IntervalIntegrable (fun t => U * ∑ i ∈ s, |w i| * ‖f i t‖ ^ 2) volume a b := by
    apply IntervalIntegrable.const_mul
    have hsum := IntervalIntegrable.sum s (fun i _ => hw i)
    convert hsum using 1
    ext t
    rw [Finset.sum_apply]
  change (∫ t in a..b, ‖∑ n ∈ I t, (∑ i ∈ s, (w i : ℂ) * F i n) * phase n‖ ^ 2) ≤ U ^ 2 * E
  simp_rw [hlinear]
  refine (intervalIntegral.integral_mono_on hab hi hh (fun t _ => hpt t)).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum (fun i _ => hw i)]
  simp_rw [intervalIntegral.integral_const_mul]
  calc
    _ ≤ U * ∑ i ∈ s, |w i| * E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hE i hi) (abs_nonneg _)) hU
    _ = U ^ 2 * E := by rw [← Finset.sum_mul]; ring

private theorem quad_rank_cut_k7q2
    (S : Finset ℕ) (H α a b R E : ℝ) (J : ℕ) (F : ℕ → ℕ → ℕ → ℂ) (l r : ℕ → ℕ)
    (hab : a ≤ b) (hE : 0 ≤ E) (hSJ : ∀ n ∈ S, n < 2 ^ J)
    (hl : ∀ n : ℕ, n < 2 ^ J → l n < 2 ^ J)
    (hr : ∀ n : ℕ, n < 2 ^ J → r n < 2 ^ J)
    (hu : ∀ aa bb : ℕ → ℂ, (∀ n, ‖aa n‖ ≤ 1) → (∀ n, ‖bb n‖ ≤ 1) →
      BlockSplit628.quadraticEnergy S H α a b
        (BlockSplit628.cofactorPairWeight R (fun e k f => F e k f * (aa e * bb f))) ≤ E)
    (aa bb : ℕ → ℂ) (ha : ∀ n, ‖aa n‖ ≤ 1) (hb : ∀ n, ‖bb n‖ ≤ 1) :
    BlockSplit628.quadraticEnergy S H α a b
      (BlockSplit628.cofactorPairWeight R (fun e k f =>
        (if l e < r f then F e k f else 0) * (aa e * bb f))) ≤ (J : ℝ) ^ 2 * E := by
  obtain ⟨cs, hmass, hcs, hrepro⟩ := BlockSplit628.cofactor_rank_separator628 J
  let w (i : Fin cs.length) : ℝ := (cs.get i).1
  let F' (i : Fin cs.length) : ℕ → ℂ :=
    BlockSplit628.cofactorPairWeight R (fun e k f =>
      F e k f * (((cs.get i).2.1 (l e) : ℂ) * aa e * (((cs.get i).2.2 (r f) : ℂ) * bb f)))
  have hsum (g : (ℝ × (ℕ → ℝ) × (ℕ → ℝ)) → ℝ) :
      (∑ i : Fin cs.length, g (cs.get i)) = (cs.map g).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (g ∘ cs.get)).sum = (cs.map g).sum
    rw [← List.map_ofFn, List.ofFn_get]
  have hRepr (e f : ℕ) (he : e < 2 ^ J) (hf : f < 2 ^ J) :
      (if l e < r f then 1 else 0 : ℂ) =
        ∑ i : Fin cs.length, (w i : ℂ) *
          ((cs.get i).2.1 (l e) : ℂ) * ((cs.get i).2.2 (r f) : ℂ) := by
    have h := hrepro (l e) (r f) (hl e he) (hr f hf)
    rw [← hsum] at h
    have hc := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at hc
    simpa only [w, mul_assoc, apply_ite, Complex.ofReal_one, Complex.ofReal_zero] using hc
  have hbound (i : Fin cs.length) :
      BlockSplit628.quadraticEnergy S H α a b (F' i) ≤ E := by
    refine hu (fun e => ((cs.get i).2.1 (l e) : ℂ) * aa e)
      (fun f => ((cs.get i).2.2 (r f) : ℂ) * bb f) ?_ ?_
    · intro e
      have hm := (hcs (cs.get i) (List.get_mem cs i) (l e)).1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (by simpa using ha e)
    · intro f
      have hm := (hcs (cs.get i) (List.get_mem cs i) (r f)).2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (by simpa using hb f)
  have hw (n : ℕ) (hn : n ∈ S) :
      BlockSplit628.cofactorPairWeight R (fun e k f =>
        (if l e < r f then F e k f else 0) * (aa e * bb f)) n =
        ∑ i : Fin cs.length, (w i : ℂ) * F' i n := by
    have hnJ : n < 2 ^ J := hSJ n hn
    simp only [F', BlockSplit628.cofactorPairWeight, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f hf => ?_
    have heN := Nat.mem_divisors.mp (Finset.mem_filter.mp he).1
    have heJ := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero heN.2) heN.1) hnJ
    have hfN := Nat.mem_divisors.mp hf
    have hfJ := lt_of_le_of_lt
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hfN.2) hfN.1).trans (Nat.div_le_self _ _)) hnJ
    rw [show (if l e < r f then F e (n / e) f else 0) =
        (if l e < r f then 1 else 0 : ℂ) * F e (n / e) f by split_ifs <;> simp,
      hRepr e f heJ hfJ, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine Eq.trans_le ?_ ((quad_energy_combination_k7q2 Finset.univ w F' S H α a b E
    hab (fun i _ => hbound i)).trans ?_)
  · unfold BlockSplit628.quadraticEnergy
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg (fun w : ℂ => ‖w‖ ^ (2 : ℕ))
    exact Finset.sum_congr rfl (fun n hn => congrArg (fun c => c *
      fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) (hw n (Finset.mem_filter.mp hn).1))
  · have hnonneg : (0 : ℝ) ≤ ∑ i : Fin cs.length, |w i| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hE
    apply pow_le_pow_left₀ hnonneg _ 2
    change (∑ i : Fin cs.length, (fun c => |c.1|) (cs.get i)) ≤ (J : ℝ)
    rw [hsum (fun c => |c.1|)]
    exact hmass

private theorem quad_rank_cuts_k7q2
    (S : Finset ℕ) (H α a b R E : ℝ) (J : ℕ) (F : ℕ → ℕ → ℕ → ℂ)
    (cuts : List ((ℕ → ℕ) × (ℕ → ℕ))) (hab : a ≤ b) (hE : 0 ≤ E)
    (hSJ : ∀ n ∈ S, n < 2 ^ J)
    (hcuts : ∀ c ∈ cuts, ∀ n : ℕ, n < 2 ^ J → c.1 n < 2 ^ J ∧ c.2 n < 2 ^ J)
    (hu : ∀ aa bb : ℕ → ℂ, (∀ n, ‖aa n‖ ≤ 1) → (∀ n, ‖bb n‖ ≤ 1) →
      BlockSplit628.quadraticEnergy S H α a b
        (BlockSplit628.cofactorPairWeight R (fun e k f => F e k f * (aa e * bb f))) ≤ E) :
    ∀ aa bb : ℕ → ℂ, (∀ n, ‖aa n‖ ≤ 1) → (∀ n, ‖bb n‖ ≤ 1) →
      BlockSplit628.quadraticEnergy S H α a b
        (BlockSplit628.cofactorPairWeight R (fun e k f =>
          (if ∀ c ∈ cuts, c.1 e < c.2 f then F e k f else 0) * (aa e * bb f))) ≤
        (J : ℝ) ^ (2 * cuts.length) * E := by
  induction cuts with
  | nil =>
    simpa using hu
  | cons c cs ih =>
    have hhead := hcuts c (List.mem_cons_self ..)
    have htail := ih (fun d hd => hcuts d (List.mem_cons_of_mem c hd))
    intro aa bb ha hb
    have h := quad_rank_cut_k7q2 S H α a b R ((J : ℝ) ^ (2 * cs.length) * E) J
      (fun e k f => if ∀ d ∈ cs, d.1 e < d.2 f then F e k f else 0) c.1 c.2 hab
      (by positivity) hSJ (fun n hn => (hhead n hn).1) (fun n hn => (hhead n hn).2)
      htail aa bb ha hb
    have hw (e k f : ℕ) :
        (if ∀ d ∈ c :: cs, d.1 e < d.2 f then F e k f else 0) =
          if c.1 e < c.2 f then (if ∀ d ∈ cs, d.1 e < d.2 f then F e k f else 0) else 0 := by
      simp only [List.forall_mem_cons]
      split_ifs <;> simp_all
    simp_rw [hw]
    refine h.trans_eq ?_
    rw [List.length_cons, Nat.mul_succ, pow_add]
    ring

private theorem block_prefix_reindex_k7q2 (z1 z0 w M D V R : ℝ) (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
      ∑ e ∈ (n / p).divisors.filter (fun e : ℕ => R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R),
        ∑ f ∈ ((n / p) / e).divisors, BlockSplit628.cofactorPrefixPair w D V e f) =
      BlockSplit628.cofactorPairWeight R (fun e k f =>
        BlockSplit628.cofactorPrefixPair w D V e f *
          ((BlockSplit628.cofactorPrimes z1 z0 M (k / f)).card : ℂ)) n := by
  let P (p : ℕ) : Prop := p.Prime ∧ z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧
    M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M
  let Q (e : ℕ) : Prop := R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R
  let G : ℕ → ℕ → ℂ := BlockSplit628.cofactorPrefixPair w D V
  unfold BlockSplit628.cofactorPairWeight
  change (∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
      ∑ e ∈ (n / p).divisors.filter Q, ∑ f ∈ ((n / p) / e).divisors, G e f) =
    ∑ e ∈ n.divisors.filter Q, ∑ f ∈ (n / e).divisors,
      G e f * ((BlockSplit628.cofactorPrimes z1 z0 M ((n / e) / f)).card : ℂ)
  rw [BlockSplit628.cofactorPrimes_eq_divisors z1 z0 M n hn.ne']
  calc
    _ = ∑ p ∈ n.divisors, ∑ e ∈ (n / p).divisors,
        if P p ∧ Q e then ∑ f ∈ ((n / p) / e).divisors, G e f else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : P p
      · simp only [show p.Prime ∧ z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧
            M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M from hp, ite_true, hp, true_and]
        exact Finset.sum_filter _ _
      · simp only [show ¬ (p.Prime ∧ z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧
            M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M) from hp, ite_false, hp, false_and,
          Finset.sum_const_zero]
    _ = ∑ e ∈ n.divisors, ∑ p ∈ (n / e).divisors,
        if P p ∧ Q e then ∑ f ∈ ((n / p) / e).divisors, G e f else 0 :=
      BlockSplit628.cofactor_divisors_swap n _
    _ = ∑ e ∈ n.divisors.filter Q, ∑ p ∈ (n / e).divisors,
        if P p then ∑ f ∈ ((n / e) / p).divisors, G e f else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      change (∑ p ∈ (n / e).divisors, if P p ∧ Q e then
        ∑ f ∈ ((n / p) / e).divisors, G e f else 0) =
          if Q e then ∑ p ∈ (n / e).divisors,
            if P p then ∑ f ∈ ((n / e) / p).divisors, G e f else 0 else 0
      by_cases he : Q e
      · simp only [he, and_true, ite_true, Nat.div_div_eq_div_mul]
        simp only [mul_comm e]
      · simp [he]
    _ = ∑ e ∈ n.divisors.filter Q, ∑ f ∈ (n / e).divisors,
        ∑ p ∈ ((n / e) / f).divisors, if P p then G e f else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      calc
        _ = ∑ p ∈ (n / e).divisors, ∑ f ∈ ((n / e) / p).divisors,
            if P p then G e f else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : P p <;> simp [hp]
        _ = _ := BlockSplit628.cofactor_divisors_swap (n / e) _
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f hf => ?_
      have hfN := Nat.mem_divisors.mp hf
      have hf0 := Nat.pos_of_dvd_of_pos hfN.1 (Nat.pos_of_ne_zero hfN.2)
      have hq := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hfN.2) hfN.1) hf0
      rw [BlockSplit628.cofactorPrimes_eq_divisors z1 z0 M _ hq.ne', ← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]


private theorem block_case3_pair_energy_k7q2
    (S : Finset ℕ) (H α x : ℝ) (z1 z0 w M D V R E : ℝ) (J : ℕ)
    (hxpos : 0 < x) (hab : x ≤ 2 * x) (hE : 0 ≤ E) (hSJ : ∀ n ∈ S, n < 2 ^ J)
    (hTypeII : ∀ aa bb : ℕ → ℂ, aa 0 = 0 → (∀ m : ℕ, ‖aa m‖ ≤ 1) →
      (∀ k : ℕ, ‖bb k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
      BlockSplit628.quadraticEnergy S H α x (2 * x)
        (fun n => ∑ e ∈ n.divisors.filter (fun e : ℕ => R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R),
          aa e * bb (n / e)) ≤ E) :
    BlockSplit628.quadraticEnergy S H α x (2 * x)
      (BlockSplit628.cofactorPairWeight R (fun e k f =>
        BlockSplit628.cofactorPrefixPair w D V e f *
          ((BlockSplit628.cofactorPrimes z1 z0 M (k / f)).card : ℂ))) ≤
      ((J : ℝ) + 2) ^ 8 * E := by
  let N : ℕ := 2 ^ J
  obtain ⟨cuts, hlen, hcutbound, hcuts⟩ := BlockSplit628.cofactor_prefix_cut_ranks N D V
  let eLocal (e : ℕ) : Prop := Squarefree e ∧
    (∀ r : ℕ, r.Prime → r ∣ e → (r : ℝ) < w) ∧ (e : ℝ) < V
  let fLocal (f : ℕ) : Prop := Squarefree f ∧
    (∀ r : ℕ, r.Prime → r ∣ f → (r : ℝ) < w) ∧ f.primeFactors.Nonempty
  let pWeight (e : ℕ) : ℂ :=
    if eLocal e then ((ArithmeticFunction.moebius e : ℤ) : ℂ) else 0
  let fWeight (f : ℕ) : ℂ :=
    if fLocal f then ((ArithmeticFunction.moebius f : ℤ) : ℂ) else 0
  let F (e k f : ℕ) : ℂ :=
    pWeight e * (fWeight f * ((BlockSplit628.cofactorPrimes z1 z0 M (k / f)).card : ℂ))
  have hmu (n : ℕ) : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hpu (e : ℕ) : ‖pWeight e‖ ≤ 1 := by
    dsimp [pWeight]
    split_ifs
    · exact hmu e
    · simp
  have hfu (f : ℕ) : ‖fWeight f‖ ≤ 1 := by
    dsimp [fWeight]
    split_ifs
    · exact hmu f
    · simp
  have htype (aa bb : ℕ → ℂ) (ha : ∀ e, ‖aa e‖ ≤ 1) (hb : ∀ f, ‖bb f‖ ≤ 1) :
      BlockSplit628.quadraticEnergy S H α x (2 * x)
        (BlockSplit628.cofactorPairWeight R (fun e k f => F e k f * (aa e * bb f))) ≤ E := by
    let a' (e : ℕ) := pWeight e * aa e
    let b' (k : ℕ) := ∑ f ∈ k.divisors,
      (fWeight f * bb f) * ((BlockSplit628.cofactorPrimes z1 z0 M (k / f)).card : ℂ)
    have ha0 : a' 0 = 0 := by simp [a', pWeight, eLocal]
    have ha' (e : ℕ) : ‖a' e‖ ≤ 1 := by
      change ‖pWeight e * aa e‖ ≤ 1
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hpu e) (norm_nonneg _)).trans (by simpa using ha e)
    have hb' (k : ℕ) : ‖b' k‖ ≤ (k.divisors.card : ℝ) ^ 2 :=
      BlockSplit628.cofactor_second_coefficient_bound z1 z0 M k
        (fun f => fWeight f * bb f) (fun f => by
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hfu f) (norm_nonneg _)).trans (by simpa using hb f))
    refine Eq.trans_le ?_ (hTypeII a' b' ha0 ha' hb')
    congr 1
    funext n
    unfold BlockSplit628.cofactorPairWeight
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [F, b', Finset.mul_sum, a']
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have hNb : N < 2 ^ (J + 2) := by
    dsimp [N]
    rw [pow_add]
    norm_num
  have hSJ' : ∀ n ∈ S, n < 2 ^ (J + 2) := fun n hn =>
    (hSJ n hn).trans (by exact_mod_cast (show 2 ^ J < 2 ^ (J + 2) by
      rw [pow_add]; norm_num))
  have hrank (c : (ℕ → ℕ) × (ℕ → ℕ)) (hc : c ∈ cuts) (n : ℕ) :
      c.1 (min n (N - 1)) < 2 ^ (J + 2) ∧ c.2 (min n (N - 1)) < 2 ^ (J + 2) := by
    have hn : min n (N - 1) < N := by
      have hp : 0 < N := by dsimp [N]; positivity
      exact (min_le_right _ _).trans_lt (by omega)
    exact ⟨(hcutbound c hc _ hn).1.trans_lt hNb, (hcutbound c hc _ hn).2.trans_lt hNb⟩
  let clips := cuts.map (fun c => (c.1 ∘ (fun n => min n (N - 1)),
    c.2 ∘ (fun n => min n (N - 1))))
  have hclipsBound (c : (ℕ → ℕ) × (ℕ → ℕ)) (hc : c ∈ clips) (n : ℕ) :
      c.1 n < 2 ^ (J + 2) ∧ c.2 n < 2 ^ (J + 2) := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact hrank d hd n
  have hclipsEq (e f : ℕ) (he : e < N) (hf : f < N) :
      (∀ c ∈ clips, c.1 e < c.2 f) ↔ ∀ c ∈ cuts, c.1 e < c.2 f := by
    have heq : min e (N - 1) = e := min_eq_left (by omega)
    have hfq : min f (N - 1) = f := min_eq_left (by omega)
    simp only [clips, List.forall_mem_map, Function.comp_apply, heq, hfq]
  have hpair (e f : ℕ) (he : e ≠ 0) (hf : f ≠ 0) (heN : e < N) (hfN : f < N) :
      BlockSplit628.cofactorPrefixPair w D V e f =
        if ∀ c ∈ clips, c.1 e < c.2 f then pWeight e * fWeight f else 0 := by
    have hsmooth :
        (∀ r : ℕ, r.Prime → r ∣ e * f → (r : ℝ) < w) ↔
          (∀ r : ℕ, r.Prime → r ∣ e → (r : ℝ) < w) ∧
          (∀ r : ℕ, r.Prime → r ∣ f → (r : ℝ) < w) := by
      constructor
      · exact fun h => ⟨fun r hr hdiv => h r hr (hdiv.trans (dvd_mul_right e f)),
          fun r hr hdiv => h r hr (hdiv.trans (dvd_mul_left f e))⟩
      · rintro ⟨h1, h2⟩ r hr hdiv
        exact ((Nat.Prime.dvd_mul hr).mp hdiv).elim (h1 r hr) (h2 r hr)
    by_cases hfn : f.primeFactors.Nonempty
    · have hh := (hclipsEq e f heN hfN).trans (hcuts e f he hf heN hfN hfn)
      have heq :
          (Squarefree e ∧ Squarefree f ∧ (∀ r : ℕ, r.Prime → r ∣ e * f → (r : ℝ) < w) ∧
            (∀ r s : ℕ, r.Prime → s.Prime → r ∣ e → s ∣ f → s < r) ∧
            D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧ (e : ℝ) < V ∧
            ∃ r : ℕ, r.Prime ∧ r ∣ f ∧ V ≤ (e : ℝ) * r) ↔
            eLocal e ∧ fLocal f ∧ (∀ c ∈ clips, c.1 e < c.2 f) := by
        rw [hsmooth, hh]
        constructor
        · rintro ⟨heS, hfS, ⟨heSm, hfSm⟩, hord, hD1, hD2, heV, hcross⟩
          exact ⟨⟨heS, heSm, heV⟩, ⟨hfS, hfSm, hfn⟩, hord, hD1, hD2, hcross⟩
        · rintro ⟨⟨heS, heSm, heV⟩, ⟨hfS, hfSm, _⟩, hord, hD1, hD2, hcross⟩
          exact ⟨heS, hfS, ⟨heSm, hfSm⟩, hord, hD1, hD2, heV, hcross⟩
      simp only [BlockSplit628.cofactorPrefixPair, heq]
      unfold pWeight fWeight
      by_cases heP : eLocal e <;> by_cases hfP : fLocal f <;> simp [heP, hfP]
    · have hx : ¬ ∃ r : ℕ, r.Prime ∧ r ∣ f ∧ V ≤ (e : ℝ) * r := by
        rintro ⟨r, hr, hrf, _⟩
        exact hfn ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrf, hf⟩⟩
      simp only [BlockSplit628.cofactorPrefixPair, hx, and_false, ite_false,
        fWeight, fLocal, hfn, mul_zero, ite_self]
  have hfull := quad_rank_cuts_k7q2 S H α x (2 * x) R E (J + 2) F clips
    hab hE hSJ' (fun c hc n _ => hclipsBound c hc n) htype
    (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  have hlen' : clips.length = 4 := by simp [clips, hlen]
  simp only [hlen', mul_one, show (2 * 4 : ℕ) = 8 by norm_num, Nat.cast_add,
    Nat.cast_ofNat] at hfull
  refine Eq.trans_le ?_ hfull
  unfold BlockSplit628.quadraticEnergy
  apply intervalIntegral.integral_congr
  intro t ht
  apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Set.uIcc_of_le hab] at ht
  have hn0 : 0 < n := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 :=
      lt_of_le_of_lt (by linarith [ht.1]) (Finset.mem_filter.mp hn).2.1
    rcases Nat.eq_zero_or_pos n with h0 | hposn
    · subst h0; simp at hpos
    · exact hposn
  have hnJ : n < N := by
    have h := hSJ n (Finset.mem_filter.mp hn).1
    simpa [N] using h
  congr 1
  unfold BlockSplit628.cofactorPairWeight
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
  obtain ⟨hem, _⟩ := Nat.mem_divisors.mp (Finset.mem_filter.mp he).1
  obtain ⟨hfm, hquot⟩ := Nat.mem_divisors.mp hf
  have he0 := ne_zero_of_dvd_ne_zero hn0.ne' hem
  have hf0 := ne_zero_of_dvd_ne_zero hquot hfm
  have heN := (Nat.le_of_dvd hn0 hem).trans_lt hnJ
  have hfN := ((Nat.le_of_dvd (Nat.pos_of_ne_zero hquot) hfm).trans (Nat.div_le_self _ _)).trans_lt hnJ
  dsimp only
  rw [hpair e f he0 hf0 heN hfN]
  split_ifs <;> simp [F, mul_assoc]


private theorem small_block_energy_k7q2
    (S : Finset ℕ) (H α x : ℝ) (z1 z0 w M : ℝ) (j J : ℕ) (E : ℝ) (B : ℝ)
    (hxpos : 0 < x) (hE : 0 ≤ E) (hSJ : ∀ n ∈ S, n < 2 ^ J)
    (hsmall_sup : (2 * M) * (2 * 2 ^ j) ≤ 4 * x ^ (1 / 4 : ℝ) * Real.log x ^ (-B))
    (hsmall_cap : 4 * x ^ (1 / 4 : ℝ) * Real.log x ^ (-B) ≤
      x ^ (1 / 4 : ℝ) / Real.log x ^ (B / 2))
    (hTypeI : ∀ R : ℝ, 1 ≤ R → R ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ (B / 2) →
      ∀ c : ℕ → ℂ, (∀ m : ℕ, ‖c m‖ ≤ (m.divisors.card : ℝ)) →
      BlockSplit628.quadraticEnergy S H α x (2 * x)
        (BlockSplit628.cofactorTypeIWeight R c) ≤ E) :
    BlockSplit628.quadraticEnergy S H α x (2 * x)
      (fun n : ℕ => ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
        ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
          (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) ≤ (J : ℝ) ^ 2 * E := by
  let D : ℝ := (2 : ℝ) ^ j
  let b (r : ℕ) : ℂ :=
    ∑ p ∈ r.divisors.filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      (if (∀ s : ℕ, s.Prime → s ∣ r / p → (s : ℝ) < w) ∧
          D ≤ ((r / p : ℕ) : ℝ) ∧ ((r / p : ℕ) : ℝ) < 2 * D
        then ((ArithmeticFunction.moebius (r / p) : ℤ) : ℂ) else 0)
  have hb (r : ℕ) : ‖b r‖ ≤ (r.divisors.card : ℝ) :=
    (block_small_bound_k7q2 z1 z0 w M j r).1
  have hdecomp (n : ℕ) :
      (∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
        ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
          (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
      ∑ r ∈ n.divisors, b r := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [BlockSplit628.cofactorPrimes, b, Nat.divisors_zero]
    · unfold BlockSplit628.cofactorPrimes
      rw [block_small_convolution_k7q2 z1 z0 w M j n hn]
  let cblk (l : ℕ) (m : ℕ) : ℂ :=
    if (2 : ℝ) ^ l ≤ (m : ℝ) ∧ (m : ℝ) < 2 * 2 ^ l then b m else 0
  have hcblk (l m : ℕ) : ‖cblk l m‖ ≤ (m.divisors.card : ℝ) := by
    dsimp only [cblk]
    by_cases h : (2 : ℝ) ^ l ≤ (m : ℝ) ∧ (m : ℝ) < 2 * 2 ^ l
    · rw [if_pos h]
      exact hb m
    · rw [if_neg h]
      simp
  have hdecomp2 (n : ℕ) (hn : n ∈ S) :
      (∑ r ∈ n.divisors, b r) =
        ∑ l ∈ Finset.range J,
          BlockSplit628.cofactorTypeIWeight ((2 : ℝ) ^ l) (cblk l) n := by
    have hpart := dyadic_partition (n.divisors) J b (fun p hp => by
      have hnne := Nat.ne_zero_of_mem_divisors hp
      have hppos := Nat.pos_of_mem_divisors hp
      have hpdiv := Nat.dvd_of_mem_divisors hp
      have hle : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hnne) hpdiv
      have hnJ : n < 2 ^ J := hSJ n hn
      exact ⟨hppos.ne', lt_of_le_of_lt hle hnJ⟩)
    rw [hpart]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold BlockSplit628.cofactorTypeIWeight
    refine Finset.sum_congr rfl fun m hm => ?_
    dsimp only [cblk]
    rw [if_pos (Finset.mem_filter.mp hm).2]
  have hEq : BlockSplit628.quadraticEnergy S H α x (2 * x)
      (fun n : ℕ => ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
        ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
          (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
      BlockSplit628.quadraticEnergy S H α x (2 * x)
        (fun n : ℕ => ∑ l ∈ Finset.range J,
          BlockSplit628.cofactorTypeIWeight ((2 : ℝ) ^ l) (cblk l) n) := by
    unfold BlockSplit628.quadraticEnergy
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
    change (∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
        ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
          (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) =
      (∑ l ∈ Finset.range J,
        BlockSplit628.cofactorTypeIWeight ((2 : ℝ) ^ l) (cblk l) n) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
    rw [hdecomp n, hdecomp2 n hnS]
  rw [hEq]
  refine dyadic_mean_square_le S J (fun l n =>
    BlockSplit628.cofactorTypeIWeight ((2 : ℝ) ^ l) (cblk l) n)
    (fun n => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H x (2 * x) E (by linarith) (fun l _ => ?_)
  by_cases hzero : ∀ m : ℕ, cblk l m = 0
  · have he : BlockSplit628.quadraticEnergy S H α x (2 * x)
        (BlockSplit628.cofactorTypeIWeight ((2 : ℝ) ^ l) (cblk l)) = 0 := by
      unfold BlockSplit628.quadraticEnergy
      have hz : ∀ t : ℝ, (∑ n ∈ S.filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
          BlockSplit628.cofactorTypeIWeight ((2 : ℝ) ^ l) (cblk l) n *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) = 0 := by
        intro t
        apply Finset.sum_eq_zero
        intro n _
        unfold BlockSplit628.cofactorTypeIWeight
        have hsum0 : (∑ m ∈ n.divisors.filter
            (fun m : ℕ => (2 : ℝ) ^ l ≤ (m : ℝ) ∧ (m : ℝ) < 2 * 2 ^ l), cblk l m) = 0 :=
          Finset.sum_eq_zero (fun m _ => hzero m)
        rw [hsum0, zero_mul]
      simp only [hz, norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by norm_num),
        intervalIntegral.integral_zero]
    change BlockSplit628.quadraticEnergy S H α x (2 * x)
      (BlockSplit628.cofactorTypeIWeight ((2 : ℝ) ^ l) (cblk l)) ≤ E
    rw [he]
    exact hE
  · push_neg at hzero
    obtain ⟨m, hm⟩ := hzero
    have hbm : b m ≠ 0 := by
      dsimp only [cblk] at hm
      by_contra hb0
      apply hm
      split_ifs <;> simp [hb0]
    have hblk : (2 : ℝ) ^ l ≤ (m : ℝ) ∧ (m : ℝ) < 2 * 2 ^ l := by
      dsimp only [cblk] at hm
      by_contra h
      exact hm (if_neg h)
    have hsm := (block_small_bound_k7q2 z1 z0 w M j m).2 hbm
    have hmle : (m : ℝ) < 4 * x ^ (1 / 4 : ℝ) * Real.log x ^ (-B) := by
      calc (m : ℝ) < (2 * M) * (2 * 2 ^ j) := by simpa [D] using hsm.2
        _ = (2 * M) * (2 * 2 ^ j) := rfl
        _ ≤ 4 * x ^ (1 / 4 : ℝ) * Real.log x ^ (-B) := hsmall_sup
    have hRle : (2 : ℝ) ^ l ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ (B / 2) := by
      have h1 : (2 : ℝ) ^ l ≤ (m : ℝ) := hblk.1
      have hlt : (2 : ℝ) ^ l < 4 * x ^ (1 / 4 : ℝ) * Real.log x ^ (-B) :=
        lt_of_le_of_lt h1 hmle
      exact le_trans hlt.le hsmall_cap
    exact hTypeI ((2 : ℝ) ^ l) (one_le_pow₀ (by norm_num)) hRle (cblk l) (hcblk l)


private theorem block_large_eq_prefix_k7q2
    (z1 z0 w M D V : ℝ) (J : ℕ) (n : ℕ)
    (hV : 1 < V) (hVD : V ≤ D) (hn : n < 2 ^ J) :
    (∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
      ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
        (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
    ∑ j ∈ Finset.range J,
      BlockSplit628.cofactorPairWeight ((2 : ℝ) ^ j) (fun e k f =>
        BlockSplit628.cofactorPrefixPair w D V e f *
          ((BlockSplit628.cofactorPrimes z1 z0 M (k / f)).card : ℂ)) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [BlockSplit628.cofactorPrimes, BlockSplit628.cofactorPairWeight]
  · have hn0 : n ≠ 0 := hpos.ne'
    have hRHS :
        (∑ j ∈ Finset.range J,
          BlockSplit628.cofactorPairWeight ((2 : ℝ) ^ j) (fun e k f =>
            BlockSplit628.cofactorPrefixPair w D V e f *
              ((BlockSplit628.cofactorPrimes z1 z0 M (k / f)).card : ℂ)) n) =
        ∑ j ∈ Finset.range J,
          ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
            ∑ e ∈ (n / p).divisors.filter (fun e : ℕ => (2 : ℝ) ^ j ≤ (e : ℝ) ∧ (e : ℝ) < 2 * (2 : ℝ) ^ j),
              ∑ f ∈ ((n / p) / e).divisors, BlockSplit628.cofactorPrefixPair w D V e f := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (block_prefix_reindex_k7q2 z1 z0 w M D V ((2 : ℝ) ^ j) n hpos).symm
    rw [hRHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [BlockSplit628.cofactorPrimes_eq_divisors z1 z0 M n hn0] at hp
    have hmem := Finset.mem_filter.mp hp
    have hpdiv := Nat.mem_divisors.mp hmem.1
    have hpprime : p.Prime := hmem.2.1
    have hk : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hpos hpdiv.1) hpprime.pos
    have eq :
        ((n / p).divisors.filter (fun d : ℕ => Squarefree d ∧
            ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
          (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D) =
        (((n / p).divisors.filter (fun d : ℕ =>
            ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
          (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D)).filter Squarefree := by
      ext d
      simp only [Finset.mem_filter]
      tauto
    have hsf :
        (∑ d ∈ ((n / p).divisors.filter (fun d : ℕ =>
            ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
          (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
        ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => Squarefree d ∧
            ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
          (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
      rw [eq]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro d hd hnot
      have h := ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        (fun hsf => hnot (Finset.mem_filter.mpr ⟨hd, hsf⟩))
      simp [h]
    rw [hsf, Eq33RouteD.Case3Core1122.moebius_block_case3_factor w V D hV hVD (n / p) hk.ne']
    exact dyadic_partition _ J _ fun e he =>
      let hed := Nat.dvd_of_mem_divisors he
      ⟨(Nat.pos_of_dvd_of_pos hed hk).ne',
        lt_of_le_of_lt ((Nat.le_of_dvd hk hed).trans (Nat.div_le_self _ _)) hn⟩


private theorem block_pair_weight_eq_zero_k7q2
    (z1 z0 w M D V R P : ℝ) (n : ℕ)
    (hw : 0 < w) (hPz : P * w ≤ V) (hgap : 2 * R ≤ P ∨ V ≤ R) :
    BlockSplit628.cofactorPairWeight R (fun e k f =>
      BlockSplit628.cofactorPrefixPair w D V e f *
        ((BlockSplit628.cofactorPrimes z1 z0 M (k / f)).card : ℂ)) n = 0 := by
  unfold BlockSplit628.cofactorPairWeight
  refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun f _ => ?_
  by_cases hzero : BlockSplit628.cofactorPrefixPair w D V e f = 0
  · simp [hzero]
  · exfalso
    have hr := BlockSplit628.cofactorPrefixPair_range hzero
    have heR : R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R := (Finset.mem_filter.mp he).2
    rcases hgap with hlow | hupper
    · have helow : (e : ℝ) < P := lt_of_lt_of_le heR.2 hlow
      have : (e : ℝ) * w < P * w := mul_lt_mul_of_pos_right helow hw
      linarith [hr.1]
    · linarith [hr.2, heR.1, hupper]

private theorem large_block_energy_k7q2
    (S : Finset ℕ) (H α x : ℝ) (z1 z0 w M D V P P' E : ℝ) (J : ℕ)
    (hxpos : 0 < x) (hV : 1 < V) (hVD : V ≤ D) (hw : 0 < w)
    (hPz : P * w ≤ V) (hP' : 2 * P' ≤ P) (hE : 0 ≤ E)
    (hSJ : ∀ n ∈ S, n < 2 ^ J)
    (hTypeII : ∀ R : ℝ, P' < R → R ≤ V → ∀ aa bb : ℕ → ℂ, aa 0 = 0 →
      (∀ e : ℕ, ‖aa e‖ ≤ 1) → (∀ k : ℕ, ‖bb k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
      BlockSplit628.quadraticEnergy S H α x (2 * x)
        (fun n => ∑ e ∈ n.divisors.filter (fun e : ℕ => R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R),
          aa e * bb (n / e)) ≤ E) :
    BlockSplit628.quadraticEnergy S H α x (2 * x)
      (fun n : ℕ => ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
        ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
          (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) ≤
      (J : ℝ) ^ 2 * ((J : ℝ) + 2) ^ 8 * E := by
  let pw (j : ℕ) : ℕ → ℂ := BlockSplit628.cofactorPairWeight ((2 : ℝ) ^ j) (fun e k f =>
    BlockSplit628.cofactorPrefixPair w D V e f *
      ((BlockSplit628.cofactorPrimes z1 z0 M (k / f)).card : ℂ))
  have hblocks : ∀ j : ℕ,
      BlockSplit628.quadraticEnergy S H α x (2 * x) (pw j) ≤ ((J : ℝ) + 2) ^ 8 * E := by
    intro j
    by_cases hR : P' < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < V
    · exact block_case3_pair_energy_k7q2 S H α x z1 z0 w M D V ((2 : ℝ) ^ j) E J
        hxpos (by linarith) hE hSJ
        (fun aa bb ha0 ha hb => hTypeII ((2 : ℝ) ^ j) hR.1 hR.2.le aa bb ha0 ha hb)
    · push_neg at hR
      have hgap : 2 * ((2 : ℝ) ^ j) ≤ P ∨ V ≤ (2 : ℝ) ^ j := by
        rcases le_or_gt ((2 : ℝ) ^ j) P' with hle | hgt
        · left; linarith
        · right; exact hR hgt
      have hzero : ∀ n : ℕ, pw j n = 0 := fun n =>
        block_pair_weight_eq_zero_k7q2 z1 z0 w M D V ((2 : ℝ) ^ j) P n hw hPz hgap
      have he : BlockSplit628.quadraticEnergy S H α x (2 * x) (pw j) = 0 := by
        unfold BlockSplit628.quadraticEnergy
        have hz : ∀ t : ℝ, (∑ n ∈ S.filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
            pw j n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) = 0 := by
          intro t
          apply Finset.sum_eq_zero
          intro n _
          rw [hzero n, zero_mul]
        simp only [hz, norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by norm_num),
          intervalIntegral.integral_zero]
      rw [he]
      positivity
  have hsum : ∀ t : ℝ, (∑ n ∈ S.filter
      (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
      (∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
        ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
          (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) =
      ∑ n ∈ S.filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
        (∑ j ∈ Finset.range J, pw j n) *
          fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
    intro t
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnJ : n < 2 ^ J := hSJ n (Finset.mem_filter.mp hn).1
    rw [block_large_eq_prefix_k7q2 z1 z0 w M D V J n hV hVD hnJ]
  unfold BlockSplit628.quadraticEnergy
  simp only [hsum]
  refine (dyadic_mean_square_le S J (fun j n => pw j n)
    (fun n : ℕ => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H x (2 * x) (((J : ℝ) + 2) ^ 8 * E) (by linarith) (fun j _ => hblocks j)).trans_eq ?_
  ring


set_option maxHeartbeats 2500000 in
private theorem second_sum_prefix_k7q2 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ (x z1 z0 w H α : ℝ) (q : ℕ) (a : ℤ) (M : ℝ),
        x0 ≤ x → Real.sqrt x ≤ H → H ≤ x →
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log x ^ B → |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) * (Real.log x ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt x * (Real.log x ^ B) ^ (-2 : ℤ) →
        BlockSplit628.quadraticEnergy (Finset.range (⌊Real.sqrt (2 * x)⌋₊ + 1)) H α x (2 * x)
          (fun n : ℕ => ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
            roughWeight w (n / p)) ≤ C * H ^ 2 / Real.log x ^ A := by
  let As : ℝ := A + 50
  have hAs : 0 < As := by dsimp [As]; linarith
  obtain ⟨B0II, CII, hB0II, hCII, hTII0⟩ :=
    BlockSplit628.cofactor_typeII_clipped_energy 2 As (by linarith)
  let B0 : ℝ := max (max (2 * B0II) (2 * (2 * As + (2 ^ (2 * 5) : ℕ) + 1)))
    (max (As + 16) 8)
  refine ⟨B0, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8)
    ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro B hB
  have hB0IIb : B0II ≤ B / 2 := by
    have h1 : 2 * B0II ≤ B := (le_max_left _ _).trans ((le_max_left _ _).trans hB)
    linarith
  have hBTypeI : 2 * As + (2 ^ (2 * 5) : ℕ) + 1 ≤ B / 2 := by
    have h1 : 2 * (2 * As + (2 ^ (2 * 5) : ℕ) + 1) ≤ B :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hB)
    calc 2 * As + (2 ^ (2 * 5) : ℕ) + 1
        = (2 * (2 * As + (2 ^ (2 * 5) : ℕ) + 1)) / 2 := by ring
      _ ≤ B / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
  have hBAs : As + 16 ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hB8 : 8 ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have hB2 : 2 ≤ B := by linarith
  let CI : ℝ := (2 * 4 ^ 15 : ℝ) +
    8 * Real.sqrt (240 * (2 : ℝ) ^ (2 ^ (2 * 5) : ℕ))
  let Kcoef : ℝ := 9 * CI + (1 + 9 * (5 : ℝ) ^ 8) * CII
  let C : ℝ := 9 * Kcoef
  have hCI0 : 0 < CI := by dsimp [CI]; positivity
  have hC0 : 0 < C := by dsimp [C, Kcoef]; positivity
  refine ⟨C, Real.exp 20, hC0, by linarith [Real.add_one_le_exp (20 : ℝ)], ?_⟩
  intro x z1 z0 w H α q a M hx hsqL hHx hcop hqlo hqhi hα hM1 hM2 hw1 hw2
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx
  have hL1 : 1 ≤ Real.log x := by
    have hx1 : Real.exp 1 ≤ Real.exp 20 := Real.exp_le_exp.mpr (by norm_num)
    exact (Real.le_log_iff_exp_le hxpos).mpr (hx1.trans hx)
  have hL16 : 16 ≤ Real.log x := by
    have hx16 : Real.exp 16 ≤ Real.exp 20 := Real.exp_le_exp.mpr (by norm_num)
    exact (Real.le_log_iff_exp_le hxpos).mpr (hx16.trans hx)
  have hL2 : 2 ≤ Real.log x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hL3 : 3 ≤ Real.log x := by linarith
  have hH0 : 0 ≤ H := le_trans (Real.sqrt_nonneg x) hsqL
  have hHpos : 0 < H := lt_of_lt_of_le (Real.sqrt_pos.mpr hxpos) hsqL
  have hx3 : 3 ≤ x := by
    have h1 := Real.add_one_le_exp (20 : ℝ)
    have h2 : (3 : ℝ) ≤ Real.exp 20 := by linarith
    exact h2.trans hx
  have hLz : (Real.log x ^ B) ^ (-2 : ℤ) = Real.log x ^ (-2 * B) := by
    rw [← Real.rpow_mul_intCast hLpos.le]
    norm_num
    ring_nf
  rw [hLz] at hM2 hw2
  have hHlow : 2 * Real.sqrt x * Real.log x ^ (2 * B) ≤ H := by
    have h2le : 2 ≤ H / Real.sqrt x * Real.log x ^ (-2 * B) := hw1.trans hw2
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hposL : 0 < Real.log x ^ (2 * B) := Real.rpow_pos_of_pos hLpos _
    have hEq : Real.log x ^ (2 * B) * Real.log x ^ (-2 * B) = 1 := by
      rw [← Real.rpow_add hLpos]
      have : 2 * B + -2 * B = 0 := by ring
      rw [this, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_right h2le (mul_nonneg hsx.le hposL.le)
    have hleft : 2 * (Real.sqrt x * Real.log x ^ (2 * B)) ≤
        (H / Real.sqrt x * Real.log x ^ (-2 * B)) *
          (Real.sqrt x * Real.log x ^ (2 * B)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    have hright : (H / Real.sqrt x * Real.log x ^ (-2 * B)) *
          (Real.sqrt x * Real.log x ^ (2 * B)) = H := by
      have hsne : (Real.sqrt x) ≠ 0 := hsx.ne'
      field_simp [hsne]
      have hLne : Real.log x ^ (-(2 * B)) * Real.log x ^ (2 * B) = 1 := by
        rw [← Real.rpow_add hLpos]
        have h0 : -(2 * B) + 2 * B = 0 := by ring
        rw [h0, Real.rpow_zero]
      rw [hLne]
    have hrew : 2 * (Real.sqrt x * Real.log x ^ (2 * B)) ≤ H := hleft.trans_eq hright
    linarith
  have hHbig : Real.sqrt x * Real.log x ^ (As + 15) ≤ H := by
    have hpow : Real.log x ^ (As + 15) ≤ Real.log x ^ (2 * B) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h1 := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg x)
    have hhalf : 0 ≤ Real.sqrt x * Real.log x ^ (As + 15) := by positivity
    nlinarith
  let Q : ℕ := ⌊Real.sqrt (2 * x)⌋₊
  let S : Finset ℕ := Finset.range (Q + 1)
  obtain ⟨J, hJpow, hJlog⟩ := BlockSplit628.cofactor_dyadic_count (by linarith : 3 ≤ x)
  have hJle : (J : ℝ) ≤ 3 * Real.log x := hJlog
  have hSJ : ∀ n ∈ S, n < 2 ^ J := by
    intro n hn
    have hle : n ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hQle : (Q : ℝ) ≤ Real.sqrt (2 * x) := Nat.floor_le (Real.sqrt_nonneg _)
    have hsqrtle : Real.sqrt (2 * x) < x := by
      rw [Real.sqrt_lt' hxpos]
      nlinarith [show (1 : ℝ) ≤ x by linarith, sq_nonneg (x - 2)]
    have hnlt : (n : ℝ) < x := lt_of_le_of_lt (by exact_mod_cast hle) (lt_of_le_of_lt hQle hsqrtle)
    exact_mod_cast lt_trans hnlt hJpow
  have hJpos : 0 < J := by
    rcases Nat.eq_zero_or_pos J with hJ0 | hJp
    · subst J; norm_num at hJpow; linarith
    · exact hJp
  let L := Real.log x
  have hLdef : L = Real.log x := rfl
  let V : ℝ := H / Real.sqrt x / Real.log x ^ B
  let P : ℝ := Real.log x ^ B
  let P' : ℝ := Real.log x ^ (B / 2)
  -- basic powers and constants
  have hPpos : 0 < P := by dsimp [P]; exact Real.rpow_pos_of_pos hLpos B
  have hPpos' : 0 < Real.log x ^ B := hPpos
  have hP'pos : 0 < P' := by dsimp [P']; exact Real.rpow_pos_of_pos hLpos (B / 2)
  have hP'leP : P' ≤ P := by
    dsimp [P', P]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hPge1 : 1 ≤ P := by dsimp [P]; exact Real.one_le_rpow hL1 (by linarith)
  have hP'ge1 : 1 ≤ P' := by dsimp [P']; exact Real.one_le_rpow hL1 (by linarith)
  have hPge4 : 4 ≤ P := by
    have hhalf : (4 : ℝ) ≤ Real.log x := by linarith
    have h2 : (4 : ℝ) ≤ Real.log x ^ (4 : ℕ) := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hhalf 4
      norm_num at h
      linarith
    have h3 : Real.log x ^ (4 : ℕ) ≤ Real.log x ^ B := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      have hB4 : (4 : ℝ) ≤ B := by linarith
      exact hB4
    exact h2.trans h3
  have hMmulB : M * Real.log x ^ B ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ (-B) := by
    have hstep : M * Real.log x ^ B ≤ (x ^ (1 / 4 : ℝ) * Real.log x ^ (-2 * B)) * Real.log x ^ B :=
      mul_le_mul_of_nonneg_right hM2 hPpos.le
    have hcomb : Real.log x ^ (-2 * B) * Real.log x ^ B = Real.log x ^ (-B) := by
      rw [← Real.rpow_add hLpos]
      congr 1
      ring
    calc M * Real.log x ^ B ≤ (x ^ (1 / 4 : ℝ) * Real.log x ^ (-2 * B)) * Real.log x ^ B := hstep
      _ = x ^ (1 / 4 : ℝ) * (Real.log x ^ (-2 * B) * Real.log x ^ B) := by ring
      _ = x ^ (1 / 4 : ℝ) * Real.log x ^ (-B) := by rw [hcomb]
  have hsmall_sup_gen : ∀ j : ℕ, (2 : ℝ) ^ j ≤ P →
      (2 * M) * (2 * 2 ^ j) ≤ 4 * x ^ (1 / 4 : ℝ) * Real.log x ^ (-B) := by
    intro j hj
    calc (2 * M) * (2 * 2 ^ j) = 4 * M * (2 : ℝ) ^ j := by ring
      _ ≤ 4 * M * P := by
        have h1 := mul_le_mul_of_nonneg_left hj (show 0 ≤ 4 * M by positivity)
        nlinarith
      _ = 4 * (M * P) := by ring
      _ ≤ 4 * (x ^ (1 / 4 : ℝ) * Real.log x ^ (-B)) := by
        simpa [P] using mul_le_mul_of_nonneg_left hMmulB (by norm_num : (0 : ℝ) ≤ 4)
      _ = 4 * x ^ (1 / 4 : ℝ) * Real.log x ^ (-B) := by ring
  have hsmall_cap : 4 * x ^ (1 / 4 : ℝ) * Real.log x ^ (-B) ≤
      x ^ (1 / 4 : ℝ) / Real.log x ^ (B / 2) := by
    have hlogcap : 4 * Real.log x ^ (-B) ≤ 1 / Real.log x ^ (B / 2) := by
      have hLBpos : 0 < Real.log x ^ B := hPpos
      have hLhpos : 0 < Real.log x ^ (B / 2) := hP'pos
      have hBhalf1 : 1 ≤ B / 2 := by linarith
      have hge4 : 4 ≤ Real.log x ^ (B / 2) := by
        have h1 := Real.rpow_le_rpow_of_exponent_le hL1 hBhalf1
        rw [Real.rpow_one] at h1
        linarith
      have hLB_eq : Real.log x ^ B = Real.log x ^ (B / 2) * Real.log x ^ (B / 2) := by
        rw [← Real.rpow_add hLpos]
        congr 1
        ring
      have hineq : 4 * Real.log x ^ (B / 2) ≤ Real.log x ^ B := by
        nlinarith [hge4, hLhpos, hLB_eq]
      have h4 : 4 * (Real.log x ^ B)⁻¹ ≤ 1 * (Real.log x ^ (B / 2))⁻¹ := by
        have h4' : 4 / Real.log x ^ B ≤ 1 / Real.log x ^ (B / 2) := by
          rw [div_le_div_iff₀ hLBpos hLhpos]
          nlinarith [hineq, hLBpos, hLhpos]
        simpa only [div_eq_mul_inv] using h4' 
      simpa only [Real.rpow_neg hLpos.le B, Real.rpow_neg hLpos.le (B / 2),
        div_eq_mul_inv] using h4
    have h1 := mul_le_mul_of_nonneg_left hlogcap (show 0 ≤ x ^ (1 / 4 : ℝ) by positivity)
    calc 4 * x ^ (1 / 4 : ℝ) * Real.log x ^ (-B)
        = x ^ (1 / 4 : ℝ) * (4 * Real.log x ^ (-B)) := by ring
      _ ≤ x ^ (1 / 4 : ℝ) * (1 / Real.log x ^ (B / 2)) := h1
      _ = x ^ (1 / 4 : ℝ) / Real.log x ^ (B / 2) := by ring
  have hlogB_le_half : Real.log x ^ (B / 2) ≤ Real.log x ^ B := hP'leP
  have hBhalf_pos : 0 < B / 2 := by linarith
  have hqloB : Real.log x ^ (B / 2) ≤ (q : ℝ) := hP'leP.trans hqlo
  have hqhiB : (q : ℝ) ≤ H / Real.log x ^ (B / 2) := by
    have hLBge : Real.log x ^ (B / 2) ≤ Real.log x ^ B := hP'leP
    have hdiv : H / Real.log x ^ B ≤ H / Real.log x ^ (B / 2) := by
      rw [div_le_div_iff₀ hPpos hP'pos]
      nlinarith [hLBge, hH0, hP'pos]
    exact hqhi.trans hdiv
  -- T bound for Type I
  have hQle3 : Q ≤ ⌊Real.sqrt (3 * x)⌋₊ := by
    dsimp [Q]
    exact Nat.floor_mono (Real.sqrt_le_sqrt (by linarith))
  have hT3 : Q + 1 ≤ ⌊Real.sqrt (3 * x)⌋₊ + 1 := by omega
  -- Type I bound function and E constants
  let EI : ℝ := CI * H ^ 2 / Real.log x ^ As
  let EII : ℝ := CII * H ^ 2 / Real.log x ^ As
  have hEI0 : 0 ≤ EI := by dsimp [EI, CI]; positivity
  have hEII0 : 0 ≤ EII := by
    dsimp [EII]
    exact div_nonneg (mul_nonneg hCII.le (sq_nonneg H)) (Real.rpow_nonneg hLpos.le _)
  have hErr : ∀ (R : ℝ)
      (hRlo : Real.log x ^ (B / 2) ≤ R) (hRhi : R ≤ H / Real.sqrt x / Real.log x ^ (B / 2)),
      ∀ aa bb : ℕ → ℂ, aa 0 = 0 → (∀ e, ‖aa e‖ ≤ 1) →
      (∀ k, ‖bb k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
      BlockSplit628.quadraticEnergy (Finset.range (Q + 1)) H α x (2 * x)
        (fun n => ∑ e ∈ n.divisors.filter (fun e : ℕ => R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R),
          aa e * bb (n / e)) ≤ EII := by
    intro R hRlo hRhi aa bb ha0 ha hb
    have hQcap : (Q : ℝ) ≤ 2 * Real.sqrt x := by
      have h1 : (Q : ℝ) ≤ Real.sqrt (2 * x) := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
        nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg x, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2)]
      linarith
    have hscale : 4 * Real.sqrt x ≤ 3 * x := by
      have hsq : (4 * Real.sqrt x) ^ 2 ≤ (3 * x) ^ 2 := by
        nlinarith [Real.sq_sqrt hxpos.le, show (1 : ℝ) ≤ x by linarith,
          sq_nonneg x]
      exact (sq_le_sq₀ (by positivity) (by positivity)).1 hsq
    have haa2 (n : ℕ) : ‖aa n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ha0]
      · have hcard : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
          exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩)
        have hsq : (1 : ℝ) ≤ (n.divisors.card : ℝ) ^ 2 := one_le_pow₀ hcard
        exact (ha n).trans hsq
    have hbound := hTII0 (B / 2) hB0IIb x x H α R hL3 hxpos hH0 hHx hscale
      Q q hQcap a hcop hqloB hqhiB hα.le hRlo hRhi aa bb haa2 hb
    exact hbound
  have hTypeIfun : ∀ R : ℝ, 1 ≤ R → R ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ (B / 2) →
      ∀ c : ℕ → ℂ, (∀ m : ℕ, ‖c m‖ ≤ (m.divisors.card : ℝ)) →
      BlockSplit628.quadraticEnergy (Finset.range (Q + 1)) H α x (2 * x)
        (BlockSplit628.cofactorTypeIWeight R c) ≤ EI := by
    intro R hR1 hRcap c hc
    have h := type_one_prefix_k7q2 As (B / 2) x x H α R (Q + 1) q a
      (by linarith) hBTypeI hL2 hxpos hH0 hHx hR1 hRcap hcop hqloB hqhiB hα.le c hc
      hT3 hL1 le_rfl hHbig
    exact h
  let blk (j n : ℕ) : ℂ :=
    ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
      ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
        (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)
  have hdecomp_f : ∀ n ∈ S,
      (fun n : ℕ => ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
        roughWeight w (n / p)) n = ∑ j ∈ Finset.range J, blk j n := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · have hP0 : BlockSplit628.cofactorPrimes z1 z0 M 0 = ∅ := by
        ext p
        simp only [BlockSplit628.cofactorPrimes, Finset.mem_filter, Finset.mem_range,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨hlt, hprime, -⟩, -⟩
        have hp0 : p = 0 := by omega
        subst p
        exact (Nat.Prime.ne_zero hprime) rfl
      simp [hP0, blk]
    · have hnJ : n < 2 ^ J := hSJ n hn
      calc
        (∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n, roughWeight w (n / p))
            = ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
                ∑ d ∈ ((n / p).divisors.filter
                  (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)),
                  ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [BlockSplit628.cofactorPrimes_eq_divisors z1 z0 M n hnpos.ne'] at hp
              have hmem := Finset.mem_filter.mp hp
              have hpdiv := Nat.mem_divisors.mp hmem.1
              have hpprime : p.Prime := hmem.2.1
              have hk : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hnpos hpdiv.1) hpprime.pos
              exact roughWeight_eq_moebius_sum w (n / p) hk
          _ = ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
                ∑ j ∈ Finset.range J,
                  ∑ d ∈ (((n / p).divisors.filter
                    (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
                    (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j)),
                    ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [BlockSplit628.cofactorPrimes_eq_divisors z1 z0 M n hnpos.ne'] at hp
              have hmem := Finset.mem_filter.mp hp
              have hpdiv := Nat.mem_divisors.mp hmem.1
              have hpprime : p.Prime := hmem.2.1
              have hk : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hnpos hpdiv.1) hpprime.pos
              refine dyadic_partition
                ((n / p).divisors.filter (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w))
                J (fun d => ((ArithmeticFunction.moebius d : ℤ) : ℂ)) fun d hd => ?_
              have hddiv := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
              have hdpos := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
              have hdle : d ≤ n := (Nat.le_of_dvd hk hddiv.1).trans (Nat.div_le_self n p)
              exact ⟨hdpos.ne', lt_of_le_of_lt hdle hnJ⟩
          _ = ∑ j ∈ Finset.range J, blk j n := Finset.sum_comm
  have hEq_energy : BlockSplit628.quadraticEnergy S H α x (2 * x)
      (fun n : ℕ => ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n, roughWeight w (n / p)) =
      BlockSplit628.quadraticEnergy S H α x (2 * x)
        (fun n : ℕ => ∑ j ∈ Finset.range J, blk j n) := by
    unfold BlockSplit628.quadraticEnergy
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hdecomp_f n (Finset.mem_filter.mp hn).1]
  let K : ℝ := Kcoef * H ^ 2 / Real.log x ^ (As - 10)
  have hdivpow_le : ∀ (a : ℝ), 0 ≤ a → ∀ {u v : ℝ}, v ≤ u →
      a / Real.log x ^ u ≤ a / Real.log x ^ v := by
    intro a ha u v huv
    have hu : 0 < Real.log x ^ u := Real.rpow_pos_of_pos hLpos u
    have hv : 0 < Real.log x ^ v := Real.rpow_pos_of_pos hLpos v
    rw [div_le_div_iff₀ hu hv]
    have hle : Real.log x ^ v ≤ Real.log x ^ u := Real.rpow_le_rpow_of_exponent_le hL1 huv
    nlinarith
  have hblk : ∀ j ∈ Finset.range J,
      BlockSplit628.quadraticEnergy S H α x (2 * x) (blk j) ≤ K := by
    intro j hj
    have hjJ : j < J := Finset.mem_range.mp hj
    have hDj1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    by_cases hsmall : (2 : ℝ) ^ j ≤ P
    · have hraw := small_block_energy_k7q2 S H α x z1 z0 w M j J EI B
        hxpos hEI0 hSJ (hsmall_sup_gen j hsmall) hsmall_cap hTypeIfun
      have hJ2 : (J : ℝ) ^ 2 ≤ 9 * (Real.log x) ^ (2 : ℝ) := by
        have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
        have hL0 : 0 ≤ Real.log x := hLpos.le
        rw [Real.rpow_two]
        nlinarith [hJle, hJ0, hL0]
      have hstep : (J : ℝ) ^ 2 * EI ≤ 9 * CI * H ^ 2 / Real.log x ^ (As - 2) := by
        have hLAs : 0 < Real.log x ^ As := Real.rpow_pos_of_pos hLpos As
        have hLAs2 : 0 < Real.log x ^ (As - 2) := Real.rpow_pos_of_pos hLpos (As - 2)
        have hAs_eq : Real.log x ^ As = Real.log x ^ (As - 2) * Real.log x ^ (2 : ℝ) := by
          rw [← Real.rpow_add hLpos]
          congr 1
          ring
        have hratio : (J : ℝ) ^ 2 / Real.log x ^ As ≤ 9 / Real.log x ^ (As - 2) := by
          rw [div_le_div_iff₀ hLAs hLAs2, hAs_eq]
          have h0 := mul_le_mul_of_nonneg_right hJ2 hLAs2.le
          refine h0.trans_eq ?_
          ring
        have hCIH2 : 0 ≤ CI * H ^ 2 := mul_nonneg hCI0.le (sq_nonneg H)
        calc (J : ℝ) ^ 2 * EI = CI * H ^ 2 * ((J : ℝ) ^ 2 / Real.log x ^ As) := by
              dsimp [EI]; ring
          _ ≤ CI * H ^ 2 * (9 / Real.log x ^ (As - 2)) :=
              mul_le_mul_of_nonneg_left hratio hCIH2
          _ = 9 * CI * H ^ 2 / Real.log x ^ (As - 2) := by ring
      have hstep2 : 9 * CI * H ^ 2 / Real.log x ^ (As - 2) ≤
          9 * CI * H ^ 2 / Real.log x ^ (As - 10) :=
        hdivpow_le (9 * CI * H ^ 2) (by positivity) (by linarith : As - 10 ≤ As - 2)
      have hKle : 9 * CI * H ^ 2 / Real.log x ^ (As - 10) ≤ K := by
        dsimp [K, Kcoef]
        have hden : 0 < Real.log x ^ (As - 10) := Real.rpow_pos_of_pos hLpos _
        apply div_le_div_of_nonneg_right ?_ hden.le
        have hposH2 : 0 ≤ H ^ 2 := sq_nonneg H
        have hcoef : 9 * CI ≤ 9 * CI + (1 + 9 * (5 : ℝ) ^ 8) * CII := by
          have : 0 ≤ (1 + 9 * (5 : ℝ) ^ 8) * CII := mul_nonneg (by positivity) hCII.le
          linarith
        exact mul_le_mul_of_nonneg_right hcoef hposH2
      exact hraw.trans (hstep.trans (hstep2.trans hKle))
    · have hPsmall : P < (2 : ℝ) ^ j := lt_of_not_ge hsmall
      by_cases hmid : (2 : ℝ) ^ j ≤ V
      · let cfun : ℕ → ℂ := fun d =>
          if (∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w) then
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0
        let dfun : ℕ → ℂ := fun k => ((BlockSplit628.cofactorPrimes z1 z0 M k).card : ℂ)
        have hcoefeq : ∀ n : ℕ,
            blk j n = ∑ e ∈ n.divisors.filter
                (fun e : ℕ => (2 : ℝ) ^ j ≤ (e : ℝ) ∧ (e : ℝ) < 2 * (2 : ℝ) ^ j),
              cfun e * dfun (n / e) := by
          intro n
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [blk, BlockSplit628.cofactorPrimes, cfun, dfun]
          · have hblk_unfold : blk j n =
                (∑ p ∈ ((Finset.range (n + 1)).filter (fun p : ℕ => p.Prime ∧
                    z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ n)).filter
                    (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
                  ∑ d ∈ ((n / p).divisors.filter
                    (fun d : ℕ => ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w)).filter
                    (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
                    ((ArithmeticFunction.moebius d : ℤ) : ℂ)) := rfl
            rw [hblk_unfold, block_middle_convolution_k7q2 z1 z0 w M j n hn]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d hd => ?_
            dsimp only [cfun, dfun]
            have hdnd : d ∈ n.divisors := hd
            have hqne : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn (Nat.mem_divisors.mp hdnd).1)
              (Nat.pos_of_mem_divisors hdnd)).ne'
            have hcard : ((BlockSplit628.cofactorPrimes z1 z0 M (n / d)).card : ℂ) =
                (((n / d).divisors.filter (fun p : ℕ => p.Prime ∧
                  z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M)).card : ℂ) := by
              rw [BlockSplit628.cofactorPrimes_eq_divisors z1 z0 M (n / d) hqne]
            rw [hcard]
            by_cases hblock : (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j <;>
              by_cases hsmooth : (∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < w) <;>
              simp [hblock, hsmooth]
        have henergy : BlockSplit628.quadraticEnergy S H α x (2 * x) (blk j) =
            BlockSplit628.quadraticEnergy S H α x (2 * x)
              (fun n : ℕ => ∑ e ∈ n.divisors.filter
                (fun e : ℕ => (2 : ℝ) ^ j ≤ (e : ℝ) ∧ (e : ℝ) < 2 * (2 : ℝ) ^ j),
                cfun e * dfun (n / e)) := by
          unfold BlockSplit628.quadraticEnergy
          apply intervalIntegral.integral_congr
          intro t _
          apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [hcoefeq n]
        have hcfun0 : cfun 0 = 0 := by
          dsimp only [cfun]
          have hnot : ¬ (∀ r : ℕ, r.Prime → r ∣ 0 → (r : ℝ) < w) := by
            intro h
            obtain ⟨p, hpgt, hpprime⟩ := Nat.exists_infinite_primes (⌈max w 0⌉₊ + 1)
            have hM0 : w ≤ (max w 0) := le_max_left w 0
            have h1 : w ≤ ((⌈max w 0⌉₊ + 1 : ℕ) : ℝ) := by
              have hceil : (max w 0 : ℝ) ≤ (⌈max w 0⌉₊ : ℝ) := Nat.le_ceil _
              have : (⌈max w 0⌉₊ : ℝ) ≤ ((⌈max w 0⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
              linarith
            have h2 : ((⌈max w 0⌉₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast hpgt
            have h3 : (p : ℝ) < w := h p hpprime (dvd_zero p)
            linarith
          rw [if_neg hnot]
        have hcfun1 (e : ℕ) : ‖cfun e‖ ≤ 1 := by
          dsimp only [cfun]
          split_ifs
          · rw [Complex.norm_intCast]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          · simp
        have hcfun_bound (n : ℕ) : ‖cfun n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · rw [hcfun0]; simp
          · have hcard : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
              exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩)
            have hsq : (1 : ℝ) ≤ (n.divisors.card : ℝ) ^ 2 := one_le_pow₀ hcard
            exact (hcfun1 n).trans hsq
        have hdfun_bound (n : ℕ) : ‖dfun n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
          dsimp only [dfun]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · have hP0 : BlockSplit628.cofactorPrimes z1 z0 M 0 = ∅ := by
              ext p
              simp only [BlockSplit628.cofactorPrimes, Finset.mem_filter, Finset.mem_range,
                Finset.notMem_empty, iff_false]
              rintro ⟨⟨hlt, hprime, -⟩, -⟩
              have hp0 : p = 0 := by omega
              subst p
              exact (Nat.Prime.ne_zero hprime) rfl
            simp [dfun, hP0]
          · have hcard : ((BlockSplit628.cofactorPrimes z1 z0 M n).card : ℂ) =
                (((n.divisors.filter (fun p : ℕ => p.Prime ∧
                  z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M)).card : ℂ)) := by
              rw [BlockSplit628.cofactorPrimes_eq_divisors z1 z0 M n hn.ne']
            rw [hcard, Complex.norm_natCast]
            have h := (block_middle_bounds_k7q2 z1 z0 w M j).2.2 n
            rw [Complex.norm_natCast] at h
            have hcard2 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
              exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩)
            have hsq : (n.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) ^ 2 := by
              nlinarith [hcard2]
            exact h.trans hsq
        have hRlo : Real.log x ^ (B / 2) ≤ (2 : ℝ) ^ j :=
          hP'leP.trans (le_of_lt hPsmall)
        have hRhi : (2 : ℝ) ^ j ≤ H / Real.sqrt x / Real.log x ^ (B / 2) := by
          refine hmid.trans ?_
          dsimp [V]
          have hsx0 : 0 ≤ H / Real.sqrt x :=
            div_nonneg hH0 (Real.sqrt_pos.mpr hxpos).le
          have hdenpos := Real.rpow_pos_of_pos hLpos B
          have hd2pos := Real.rpow_pos_of_pos hLpos (B / 2)
          rw [div_le_div_iff₀ hdenpos hd2pos]
          nlinarith [hP'leP, hsx0, hd2pos]
        have hbound := hErr ((2 : ℝ) ^ j) hRlo hRhi cfun dfun hcfun0 hcfun1 hdfun_bound
        have hmidle : EII ≤ K := by
          have h1 : EII ≤ Kcoef * H ^ 2 / Real.log x ^ (As - 10) := by
            have hcoef : CII ≤ Kcoef := by
              dsimp [Kcoef]
              have : 0 ≤ (1 + 9 * (5 : ℝ) ^ 8) * CII := mul_nonneg (by positivity) hCII.le
              linarith
            have h1' : EII ≤ CII * H ^ 2 / Real.log x ^ (As - 10) := by
              dsimp [EII]
              refine (le_of_eq ?_).trans (hdivpow_le (CII * H ^ 2) (by positivity)
                (by linarith : As - 10 ≤ As))
              rfl
            refine h1'.trans ?_
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef (sq_nonneg H))
              (Real.rpow_pos_of_pos hLpos _).le
          exact h1
        exact (henergy.le.trans hbound).trans hmidle
      · have hVlt : V < (2 : ℝ) ^ j := lt_of_not_ge hmid
        have hVge2 : 2 * Real.log x ^ B ≤ V := by
          have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
          have hEq2 : Real.log x ^ (2 * B) = Real.log x ^ B * Real.log x ^ B := by
            rw [show 2 * B = B + B by ring, Real.rpow_add hLpos]
          calc 2 * Real.log x ^ B
              = (2 * Real.sqrt x * (Real.log x ^ B * Real.log x ^ B)) /
                  (Real.sqrt x * Real.log x ^ B) := by
                have hsne : Real.sqrt x ≠ 0 := hsx.ne'
                have hPne : Real.log x ^ B ≠ 0 := hPpos.ne'
                field_simp [hsne, hPne]
            _ = (2 * Real.sqrt x * Real.log x ^ (2 * B)) /
                  (Real.sqrt x * Real.log x ^ B) := by rw [← hEq2]
            _ ≤ H / (Real.sqrt x * Real.log x ^ B) := by
                refine div_le_div_of_nonneg_right hHlow ?_
                positivity
            _ = V := by dsimp [V]; ring
        have hVgt1 : 1 < V := by
          have h2 : 2 ≤ 2 * Real.log x ^ B := by linarith [hPge1]
          linarith
        have hPz : P * w ≤ V := by
          have hw' : w ≤ H / Real.sqrt x * Real.log x ^ (-2 * B) := hw2
          have hposP : 0 < P := hPpos
          have h1 : P * w ≤ P * (H / Real.sqrt x * Real.log x ^ (-2 * B)) :=
            mul_le_mul_of_nonneg_left hw' hPpos.le
          have hcomb : P * Real.log x ^ (-2 * B) = Real.log x ^ (-B) := by
            dsimp [P]
            rw [← Real.rpow_add hLpos]
            congr 1
            ring
          calc P * w ≤ P * (H / Real.sqrt x * Real.log x ^ (-2 * B)) := h1
            _ = H / Real.sqrt x * (P * Real.log x ^ (-2 * B)) := by ring
            _ = H / Real.sqrt x * Real.log x ^ (-B) := by rw [hcomb]
            _ = H / Real.sqrt x / Real.log x ^ B := by
                rw [Real.rpow_neg hLpos.le B, div_eq_mul_inv, div_eq_mul_inv]
            _ = V := rfl
        have hP'2 : 2 * P' ≤ P := by
          have hge : 2 ≤ Real.log x ^ (B / 2) := by
            have h1 : Real.log x ^ (1 : ℝ) ≤ Real.log x ^ (B / 2) :=
              Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            rw [Real.rpow_one] at h1
            linarith
          have hEqP : P = P' * P' := by
            dsimp [P, P']
            rw [← Real.rpow_add hLpos]
            congr 1
            ring
          calc 2 * P' ≤ P' * P' := mul_le_mul_of_nonneg_right hge hP'pos.le
            _ = P := hEqP.symm
        have hTypeII_large : ∀ R : ℝ, P' < R → R ≤ V →
            ∀ aa bb : ℕ → ℂ, aa 0 = 0 → (∀ e : ℕ, ‖aa e‖ ≤ 1) →
            (∀ k : ℕ, ‖bb k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
            BlockSplit628.quadraticEnergy S H α x (2 * x)
              (fun n => ∑ e ∈ n.divisors.filter (fun e : ℕ => R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R),
                aa e * bb (n / e)) ≤ EII := by
          intro R hRgt hRV aa bb ha0 ha hb
          have hRlo : Real.log x ^ (B / 2) ≤ R := le_of_lt hRgt
          have hRhi : R ≤ H / Real.sqrt x / Real.log x ^ (B / 2) := by
            refine hRV.trans ?_
            dsimp [V]
            have hsx0 : 0 ≤ H / Real.sqrt x :=
              div_nonneg hH0 (Real.sqrt_pos.mpr hxpos).le
            have hdenpos := Real.rpow_pos_of_pos hLpos B
            have hd2pos := Real.rpow_pos_of_pos hLpos (B / 2)
            rw [div_le_div_iff₀ hdenpos hd2pos]
            nlinarith [hP'leP, hsx0, hd2pos]
          exact hErr R hRlo hRhi aa bb ha0 ha hb
        have hraw := large_block_energy_k7q2 S H α x z1 z0 w M ((2 : ℝ) ^ j) V P P' EII J
          hxpos hVgt1 (le_of_lt hVlt) (by linarith) hPz hP'2 hEII0 hSJ hTypeII_large
        show BlockSplit628.quadraticEnergy S H α x (2 * x) (blk j) ≤ K
        refine hraw.trans ?_
        have hJ2 : (J : ℝ) ^ 2 ≤ 9 * (Real.log x) ^ (2 : ℝ) := by
          have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
          have hL0 : 0 ≤ Real.log x := hLpos.le
          rw [Real.rpow_two]
          nlinarith [hJle, hJ0, hL0]
        have hJ2p : (J : ℝ) + 2 ≤ 5 * Real.log x := by
          have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
          nlinarith [hJle, hL1]
        have hpow8 : ((J : ℝ) + 2) ^ 8 ≤ (5 * Real.log x) ^ 8 :=
          pow_le_pow_left₀ (by positivity) hJ2p 8
        have hprod : (J : ℝ) ^ 2 * ((J : ℝ) + 2) ^ 8 ≤ 9 * (5 : ℝ) ^ 8 * (Real.log x) ^ (10 : ℝ) := by
          have h1 : (J : ℝ) ^ 2 * ((J : ℝ) + 2) ^ 8 ≤
              (9 * (Real.log x) ^ (2 : ℝ)) * (5 * Real.log x) ^ 8 := by
            apply mul_le_mul hJ2 hpow8 (by positivity) (by positivity)
          have h2 : (9 * (Real.log x) ^ (2 : ℝ)) * (5 * Real.log x) ^ 8 =
              9 * 5 ^ 8 * (Real.log x) ^ (10 : ℝ) := by
            rw [Real.rpow_two]
            have h10 : (Real.log x) ^ (10 : ℝ) =
                (Real.log x ^ 2) * (Real.log x ^ 8) := by
              rw [show (10 : ℝ) = 2 + 8 by norm_num, Real.rpow_add hLpos,
                show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
                show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rw [h10]
            ring
          exact h1.trans_eq h2
        calc (J : ℝ) ^ 2 * ((J : ℝ) + 2) ^ 8 * EII
            ≤ 9 * (5 : ℝ) ^ 8 * (Real.log x) ^ (10 : ℝ) *
                (CII * H ^ 2 / Real.log x ^ As) := by
              have hEII_le : EII = CII * H ^ 2 / Real.log x ^ As := by rfl
              rw [hEII_le]
              exact mul_le_mul_of_nonneg_right hprod
                (by positivity)
          _ = 9 * (5 : ℝ) ^ 8 * CII * H ^ 2 /
                Real.log x ^ (As - 10) := by
              have hpow_eq : Real.log x ^ As = Real.log x ^ (As - 10) * Real.log x ^ (10 : ℝ) := by
                rw [← Real.rpow_add hLpos]
                congr 1
                ring
              rw [hpow_eq]
              have hLp10ne : Real.log x ^ (As - 10) ≠ 0 := by positivity
              have hL10ne : Real.log x ^ (10 : ℝ) ≠ 0 := by positivity
              field_simp [hLp10ne, hL10ne]
          _ ≤ K := by
              dsimp [K, Kcoef]
              have hden : 0 < Real.log x ^ (As - 10) := Real.rpow_pos_of_pos hLpos _
              apply div_le_div_of_nonneg_right ?_ hden.le
              have hcoefle : 9 * (5 : ℝ) ^ 8 * CII ≤ 9 * CI + (1 + 9 * (5 : ℝ) ^ 8) * CII := by
                have h1 : 0 ≤ 9 * CI := by positivity
                have h2 : 0 ≤ CII := hCII.le
                nlinarith
              exact mul_le_mul_of_nonneg_right hcoefle (sq_nonneg H)
  have hKnonneg : 0 ≤ K := by dsimp [K, Kcoef]; positivity
  change BlockSplit628.quadraticEnergy S H α x (2 * x)
    (fun n : ℕ => ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
      roughWeight w (n / p)) ≤ C * H ^ 2 / Real.log x ^ A
  rw [hEq_energy]
  refine (dyadic_mean_square_le S J blk
    (fun n : ℕ => fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H x (2 * x) K (by linarith) (fun j hj => hblk j hj)).trans ?_
  have hfinal : (J : ℝ) ^ 2 * K ≤ C * H ^ 2 / Real.log x ^ A := by
    have hJ2 : (J : ℝ) ^ 2 ≤ 9 * (Real.log x) ^ (2 : ℝ) := by
      have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
      have hL0 : 0 ≤ Real.log x := hLpos.le
      rw [Real.rpow_two]
      nlinarith [hJle, hJ0, hL0]
    have h1 : (J : ℝ) ^ 2 * K ≤ 9 * Kcoef * H ^ 2 / Real.log x ^ (As - 12) := by
      dsimp [K]
      have hden : 0 < Real.log x ^ (As - 10) := Real.rpow_pos_of_pos hLpos _
      have hKcoefn : 0 ≤ Kcoef := by dsimp [Kcoef]; positivity
      calc (J : ℝ) ^ 2 * (Kcoef * H ^ 2 / Real.log x ^ (As - 10))
          = Kcoef * H ^ 2 * ((J : ℝ) ^ 2 / Real.log x ^ (As - 10)) := by ring
        _ ≤ Kcoef * H ^ 2 * (9 * (Real.log x) ^ (2 : ℝ) / Real.log x ^ (As - 10)) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hKcoefn (sq_nonneg H))
            exact div_le_div_of_nonneg_right hJ2 hden.le
        _ = 9 * Kcoef * H ^ 2 / Real.log x ^ (As - 12) := by
            have hden2 : 0 < Real.log x ^ (As - 12) := Real.rpow_pos_of_pos hLpos _
            have hpow_eq : Real.log x ^ (As - 10) =
                Real.log x ^ (As - 12) * Real.log x ^ (2 : ℝ) := by
              rw [← Real.rpow_add hLpos]
              congr 1
              ring
            rw [hpow_eq]
            have hne1 : Real.log x ^ (As - 12) ≠ 0 := hden2.ne'
            have hne2 : Real.log x ^ (2 : ℝ) ≠ 0 := by positivity
            field_simp [hne1, hne2] <;> ring
    have h2 : 9 * Kcoef * H ^ 2 / Real.log x ^ (As - 12) ≤
        9 * Kcoef * H ^ 2 / Real.log x ^ A := by
      refine hdivpow_le (9 * Kcoef * H ^ 2) (by positivity) ?_
      dsimp [As]
      linarith
    calc (J : ℝ) ^ 2 * K ≤ 9 * Kcoef * H ^ 2 / Real.log x ^ (As - 12) := h1
      _ ≤ 9 * Kcoef * H ^ 2 / Real.log x ^ A := h2
      _ = C * H ^ 2 / Real.log x ^ A := by rfl
  exact hfinal

/-- The mean square of a short sum over a finite set is at most twice the sum of
the mean squares over a predicate part and its complement. -/
private theorem split_filter_sum_sq_interval_le (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (c : ℕ → ℂ) (H a b K1 K2 : ℝ) (hab : a ≤ b)
    (e1 : (∫ t in a..b,
      ‖∑ m ∈ (S.filter P).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤ K1)
    (e2 : (∫ t in a..b,
      ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤ K2) :
    (∫ t in a..b,
      ‖∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
      2 * K1 + 2 * K2 := by
  have hI0 := short_sum_sq_intervalIntegrable S c H a b
  have hI1 := short_sum_sq_intervalIntegrable (S.filter P) c H a b
  have hI2 := short_sum_sq_intervalIntegrable (S.filter (fun m : ℕ => ¬ P m)) c H a b
  have hle : (∫ t in a..b,
        ‖∑ m ∈ S.filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
      ∫ t in a..b,
        (2 * ‖∑ m ∈ (S.filter P).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 +
          2 * ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on hab hI0
      ((hI1.const_mul 2).add (hI2.const_mul 2)) ?_
    intro t _
    have hsum : (∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) =
        (∑ m ∈ (S.filter P).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) +
        (∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)) P c]
      congr 1
      · apply Finset.sum_congr
        · ext m
          simp only [Finset.mem_filter]
          tauto
        · intro m _
          rfl
      · apply Finset.sum_congr
        · ext m
          simp only [Finset.mem_filter]
          tauto
        · intro m _
          rfl
    rw [hsum]
    set u := ∑ m ∈ (S.filter P).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m
    set v := ∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m
    have h := norm_add_le u v
    have hu := norm_nonneg u
    have hv := norm_nonneg v
    have h2 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hadd : (∫ t in a..b,
        2 * ‖∑ m ∈ (S.filter P).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 +
          2 * ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) =
      2 * (∫ t in a..b,
        ‖∑ m ∈ (S.filter P).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) +
      2 * (∫ t in a..b,
        ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := by
    rw [intervalIntegral.integral_add (hI1.const_mul 2) (hI2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  calc (∫ t in a..b,
        ‖∑ m ∈ S.filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2)
      ≤ ∫ t in a..b,
          (2 * ‖∑ m ∈ (S.filter P).filter
                (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 +
            2 * ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
                (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := hle
    _ = 2 * (∫ t in a..b,
          ‖∑ m ∈ (S.filter P).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) +
        2 * (∫ t in a..b,
          ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := hadd
    _ ≤ 2 * K1 + 2 * K2 := by linarith

private theorem full_left_half_k7q2 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 4 → Real.sqrt (Y / 4) ≤ H → H ≤ Y / 4 →
        IsCoprime a (q : ℤ) → Real.log (Y / 4) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 4) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 4) ^ (1 / 4 : ℝ) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 4) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 4)..(Y / 2),
          ‖∑ m ∈ (squareWindow (Y)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 4) ^ A := by
  obtain ⟨B0, hB0, h⟩ := LeftHalf1122.lemma34_split 0 A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hk⟩ := h B hB
  refine ⟨C, max x0 2, hC, le_max_right _ _, ?_⟩
  intro Y z1 z0 w H α q a M hY hHlo hHhi hcop hqlo hqhi happ hM hMcap hw hwcap
  let x := Y / 4
  let L := Real.log x
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hY
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hLz : (L ^ B) ^ (-2 : ℤ) = L ^ (-2 * B) := by
    rw [← Real.rpow_mul_intCast hL.le]
    norm_num
    ring_nf
  rw [hLz] at hMcap hwcap
  have ham : ∀ m : ℕ, ‖if m.Prime ∧ z1 ≤ (m : ℝ) ∧ (m : ℝ) < z0 then (1 : ℂ) else 0‖ ≤
      (m.divisors.card : ℝ) ^ (0 : ℕ) := by
    intro m
    simp only [pow_zero]
    split_ifs <;> simp
  have hcut : w ≤ H * x ^ (-1 / 2 : ℝ) * L ^ (-2 * B) := by
    rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv]
    exact hwcap
  have hkey := hk x H ((le_max_left _ _).trans hY)
    (by rw [← Real.sqrt_eq_rpow]; exact hHlo) hHhi α q a hcop hqlo
    (by rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]; exact hqhi)
    happ _ ham M w hM hMcap hw hcut
  have hright : 2 * x = Y / 2 := by dsimp [x]; ring
  rw [hright] at hkey
  refine (le_of_eq ?_).trans (hkey.trans_eq ?_)
  · apply intervalIntegral.integral_congr
    have hab : Y / 4 ≤ Y / 2 := by dsimp [x] at hx0; linarith
    rw [Set.uIcc_of_le hab]
    intro t ht
    have hroot : Real.sqrt Y / 2 = Real.sqrt x := by
      rw [show Y = 4 * x by dsimp [x]; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [show Real.sqrt (4 : ℝ) = 2 by norm_num]
      ring
    have hwin (n : ℕ) (hlo : t < (n : ℝ) ^ 2) (hhi : (n : ℝ) ^ 2 ≤ t + H) : n ∈ squareWindow Y := by
      have hlow : Real.sqrt x ≤ (n : ℝ) := (Real.sqrt_le_left (Nat.cast_nonneg n)).2
        (by linarith [ht.1, hlo])
      have hu : (n : ℝ) < Real.sqrt Y := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        dsimp [x] at hx0 hHhi
        linarith [ht.2, hhi]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hu.le)),
        hroot.trans_le hlow, hu⟩
    have hk (n : ℕ) (hn : (n : ℝ) ^ 2 ≤ t + H) : n ≤ ⌊Real.sqrt (3 * x)⌋₊ := by
      apply Nat.le_floor
      rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
      exact Real.sqrt_le_sqrt (by dsimp [x] at hHhi ⊢; linarith [ht.2])
    exact congrArg (fun v : ℂ => ‖v‖ ^ (2 : ℕ))
      (LeftHalf1122.block_sum_reindex Y x t H z1 z0 M w α (by linarith [ht.1]) hwin hk)
  · rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]


private theorem band_upper_le_k7q2 (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (c : ℕ → ℂ) (H a b Kf Kl : ℝ) (hab : a ≤ b)
    (hf : (∫ t in a..b, ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤ Kf)
    (hl : (∫ t in a..b, ‖∑ m ∈ (S.filter P).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤ Kl) :
    (∫ t in a..b, ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
      2 * Kf + 2 * Kl := by
  have hI0 := short_sum_sq_intervalIntegrable S c H a b
  have hI1 := short_sum_sq_intervalIntegrable (S.filter P) c H a b
  have hI2 := short_sum_sq_intervalIntegrable (S.filter (fun m : ℕ => ¬ P m)) c H a b
  have hle : (∫ t in a..b, ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) ≤
      ∫ t in a..b, (2 * ‖∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 +
        2 * ‖∑ m ∈ (S.filter P).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on hab hI2
      ((hI0.const_mul 2).add (hI1.const_mul 2)) ?_
    intro t _
    let u := ∑ m ∈ (S.filter P).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m
    let v := ∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m
    have hsum : (∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) = u + v := by
      have h0 := Finset.sum_filter_add_sum_filter_not
        (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)) P c
      rw [← h0]
      congr 1
      · apply Finset.sum_congr
        · ext m; simp only [Finset.mem_filter]; tauto
        · intro m _; rfl
      · apply Finset.sum_congr
        · ext m; simp only [Finset.mem_filter]; tauto
        · intro m _; rfl
    rw [hsum]
    have hu_eq : (∑ m ∈ (S.filter P).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) = u := rfl
    have hv_eq : (∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) = v := rfl
    rw [hu_eq, hv_eq]
    change ‖v‖ ^ 2 ≤ 2 * ‖u + v‖ ^ 2 + 2 * ‖u‖ ^ 2
    have hnorm : ‖v‖ ≤ ‖u + v‖ + ‖u‖ := by
      calc ‖v‖ = ‖(u + v) - u‖ := by congr 1; abel
        _ ≤ ‖u + v‖ + ‖u‖ := norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg v) hnorm 2
    have huv := norm_nonneg (u + v)
    have hu := norm_nonneg u
    nlinarith [sq_nonneg (‖u + v‖ - ‖u‖)]
  have hadd : (∫ t in a..b, (2 * ‖∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 +
        2 * ‖∑ m ∈ (S.filter P).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2)) =
      2 * (∫ t in a..b, ‖∑ m ∈ S.filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) +
        2 * (∫ t in a..b, ‖∑ m ∈ (S.filter P).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := by
    rw [intervalIntegral.integral_add (hI0.const_mul 2) (hI1.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact hle.trans (hadd.le.trans (by linarith))

/-- LEAF Lower-band step: prove the logarithmically saved mean-square estimate after
restricting the square-window indices to squares at most half the window size. -/
theorem leaf_left_half_lemma34_lower_band (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 4 → Real.sqrt (Y / 4) ≤ H → H ≤ Y / 4 →
        IsCoprime a (q : ℤ) → Real.log (Y / 4) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 4) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 4) ^ (1 / 4 : ℝ) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 4) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 4)..(Y / 2),
          ‖∑ m ∈ ((squareWindow (Y)).filter
              (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y / 2)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 4) ^ A := by
  obtain ⟨B0, hB0, hbound⟩ := second_sum_prefix_k7q2 A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx02, hk⟩ := hbound B hB
  refine ⟨C, x0, hC, hx02, ?_⟩
  intro Y z1 z0 w H α q a M hx hsq hHx hcop hqlo hqhi hα hM1 hM2 hw1 hw2
  have hx2 : 2 ≤ Y / 4 := hx02.trans hx
  have hxpos : 0 < Y / 4 := by linarith
  have hYpos : 0 < Y := by linarith [hx2]
  have hq := hk (Y / 4) z1 z0 w H α q a M hx hsq hHx hcop hqlo hqhi hα
    hM1 hM2 hw1 hw2
  have heq :
      (∫ t in (Y / 4)..(Y / 2),
        ‖∑ m ∈ ((squareWindow (Y)).filter
            (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y / 2)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
              z1 ≤ (p : ℝ) ∧
              (p : ℝ) < z0 ∧
              p ∣ m)).filter
              (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
            roughWeight (w) (m / p)) *
            fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
      BlockSplit628.quadraticEnergy (Finset.range (⌊Real.sqrt (2 * (Y / 4))⌋₊ + 1))
        H α (Y / 4) (2 * (Y / 4))
        (fun n : ℕ => ∑ p ∈ BlockSplit628.cofactorPrimes z1 z0 M n,
          roughWeight w (n / p)) := by
    unfold BlockSplit628.quadraticEnergy
    rw [show 2 * (Y / 4) = Y / 2 by ring]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : Y / 4 ≤ Y / 2)] at ht
    apply congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ))
    have hset : ((squareWindow (Y)).filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y / 2)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) =
        (Finset.range (⌊Real.sqrt (Y / 2)⌋₊ + 1)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) := by
        ext n
        simp only [Finset.mem_filter, squareWindow, Finset.mem_range]
        constructor
        · rintro ⟨⟨⟨_, hl, hu⟩, hleY⟩, htn, hHn⟩
          refine ⟨?_, htn, hHn⟩
          apply Nat.lt_succ_of_le
          apply Nat.le_floor
          exact (Real.le_sqrt (Nat.cast_nonneg n) (by linarith [hYpos])).2
            (by simpa using hleY)
        · rintro ⟨hnr, htn, hHn⟩
          have hlefloor : n ≤ ⌊Real.sqrt (Y / 2)⌋₊ := Nat.lt_succ_iff.mp hnr
          have hlefloor' : (n : ℝ) ≤ (⌊Real.sqrt (Y / 2)⌋₊ : ℝ) := by
            exact_mod_cast hlefloor
          have hnQ : (n : ℝ) ≤ Real.sqrt (Y / 2) :=
            hlefloor'.trans (Nat.floor_le (Real.sqrt_nonneg _))
          have hn2 : (n : ℝ) ^ 2 ≤ Y / 2 := by
            have h1 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnQ 2
            have h2 : Real.sqrt (Y / 2) ^ 2 = Y / 2 :=
              Real.sq_sqrt (by linarith [hYpos])
            exact h1.trans_eq h2
          have hleY : (n : ℝ) ^ 2 ≤ Y / 2 := hn2
          have hlow : Real.sqrt Y / 2 ≤ (n : ℝ) := by
            have hsquare : (Real.sqrt Y / 2) ^ 2 = Y / 4 := by
              rw [div_pow, Real.sq_sqrt (by linarith [hYpos])]
              norm_num
            have h2 : (Real.sqrt Y / 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
              rw [hsquare]
              nlinarith [htn, ht.1]
            exact (sq_le_sq₀ (by positivity) (Nat.cast_nonneg n)).1 h2
          have hhigh : (n : ℝ) < Real.sqrt Y := by
            rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
            apply Real.sqrt_lt_sqrt (sq_nonneg _)
            have ht2 : t ≤ Y / 2 := ht.2
            have hHY : H ≤ Y / 4 := hHx
            nlinarith [hHn, ht2, hHY, hYpos]
          have hmem : n < ⌊Real.sqrt Y⌋₊ + 1 ∧ Real.sqrt Y / 2 ≤ (n : ℝ) ∧
              (n : ℝ) < Real.sqrt Y :=
            ⟨Nat.lt_succ_of_le (Nat.le_floor hhigh.le), hlow, hhigh⟩
          exact ⟨⟨hmem, hleY⟩, htn, hHn⟩
    rw [hset]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
  rw [heq]
  exact hq

/-- LEAF Upper-band step: prove the logarithmically saved mean-square estimate on the
complementary square-window indices, whose squares exceed half the window size. -/
theorem leaf_left_half_lemma34_upper_band (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 4 → Real.sqrt (Y / 4) ≤ H → H ≤ Y / 4 →
        IsCoprime a (q : ℤ) → Real.log (Y / 4) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 4) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 4) ^ (1 / 4 : ℝ) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 4) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 4)..(Y / 2),
          ‖∑ m ∈ ((squareWindow (Y)).filter
              (fun m : ℕ => ¬ ((m : ℝ) ^ 2 ≤ Y / 2))).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 4) ^ A := by
  obtain ⟨Bf, hBf, hfull⟩ := full_left_half_k7q2 A hA
  obtain ⟨Bl, hBl, hlow⟩ := leaf_left_half_lemma34_lower_band A hA
  refine ⟨max Bf Bl, lt_of_lt_of_le hBf (le_max_left _ _), fun B hB => ?_⟩
  have hBf' : Bf ≤ B := (le_max_left _ _).trans hB
  have hBl' : Bl ≤ B := (le_max_right _ _).trans hB
  obtain ⟨Cf, xf, hCf, hxf2, kf⟩ := hfull B hBf'
  obtain ⟨Cl, xl, hCl, hxl2, kl⟩ := hlow B hBl'
  refine ⟨2 * Cf + 2 * Cl, max xf xl, by linarith, hxf2.trans (le_max_left _ _), ?_⟩
  intro Y z1 z0 w H α q a M hx hsq hHx hcop hqlo hqhi hα hM1 hM2 hw1 hw2
  have hxf' : xf ≤ Y / 4 := (le_max_left _ _).trans hx
  have hxl' : xl ≤ Y / 4 := (le_max_right _ _).trans hx
  have ef := kf Y z1 z0 w H α q a M hxf' hsq hHx hcop hqlo hqhi hα hM1 hM2 hw1 hw2
  have el := kl Y z1 z0 w H α q a M hxl' hsq hHx hcop hqlo hqhi hα hM1 hM2 hw1 hw2
  let coef : ℕ → ℂ := fun m =>
    (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      roughWeight w (m / p)) * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hab : Y / 4 ≤ Y / 2 := by
    have h2 : 2 ≤ Y / 4 := hxf2.trans hxf'
    linarith
  have hb := band_upper_le_k7q2 (squareWindow Y) (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y / 2)
    coef H (Y / 4) (Y / 2) (Cf * H ^ 2 / Real.log (Y / 4) ^ A)
    (Cl * H ^ 2 / Real.log (Y / 4) ^ A) hab ef el
  exact hb.trans (le_of_eq (by ring))

/-- Assemble the two disjoint index bands, paying two factors of two in the constant. -/
theorem leaf_left_half_lemma34_instance_split (A : ℝ) (hA : 0 < A) : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ, x0 ≤ Y / 4 → Real.sqrt (Y / 4) ≤ H → H ≤ Y / 4 → IsCoprime a (q : ℤ) → Real.log (Y / 4) ^ B ≤ (q : ℝ) → (q : ℝ) ≤ H / Real.log (Y / 4) ^ B → |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 → 1 ≤ M → M ≤ (Y / 4) ^ (1 / 4 : ℝ) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) → 2 ≤ w → w ≤ H / Real.sqrt (Y / 4) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) → (∫ t in (Y / 4)..(Y / 2), ‖∑ m ∈ (squareWindow (Y)).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧ z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M), roughWeight (w) (m / p)) * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ C * H ^ 2 / Real.log (Y / 4) ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_left_half_lemma34_lower_band A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_left_half_lemma34_upper_band A hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _), fun B hB => ?_⟩
  obtain ⟨C1, x1, hC1, hx1, k1⟩ := h1 B ((le_max_left _ _).trans hB)
  obtain ⟨C2, x2, hC2, hx2, k2⟩ := h2 B ((le_max_right _ _).trans hB)
  refine ⟨2 * C1 + 2 * C2, max x1 x2, by linarith, hx1.trans (le_max_left _ _), ?_⟩
  intro Y z1 z0 w H α q a M hx hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have hxa : x1 ≤ Y / 4 := (le_max_left _ _).trans hx
  have hxb : x2 ≤ Y / 4 := (le_max_right _ _).trans hx
  have e1 := k1 Y z1 z0 w H α q a M hxa hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have e2 := k2 Y z1 z0 w H α q a M hxb hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have hsplit := split_filter_sum_sq_interval_le
    (squareWindow Y)
    (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y / 2)
    (fun m : ℕ =>
      (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
          z1 ≤ (p : ℝ) ∧
          (p : ℝ) < z0 ∧
          p ∣ m)).filter
          (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        roughWeight (w) (m / p)) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (Y / 4) (Y / 2) (C1 * H ^ 2 / Real.log (Y / 4) ^ A)
    (C2 * H ^ 2 / Real.log (Y / 4) ^ A) (by linarith) e1 e2
  refine hsplit.trans ?_
  have hk : (2 * C1 + 2 * C2) * H ^ 2 / Real.log (Y / 4) ^ A =
      2 * (C1 * H ^ 2 / Real.log (Y / 4) ^ A) +
        2 * (C2 * H ^ 2 / Real.log (Y / 4) ^ A) := by
    ring
  rw [hk]

end LeanLab.KumchevLiu2007.Eq33RouteD
