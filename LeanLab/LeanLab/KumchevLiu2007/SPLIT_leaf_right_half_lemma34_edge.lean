/-
Kumchev and Liu 2007, page 10 Lemma 3.3, the edge part of the right half of the second sum
on display 52, burst-20261127 S3-30.

SPLIT of `Eq33RouteD.S3RightHalf.leaf_right_half_lemma34_edge` of
SPLIT_S3_leaf_right_half_lemma34_instance.lean. The target is the mean square over
[Y / 2, Y] of the short sum over m at least the square root of Y with t < m^2 at most
t + H, for the prime cofactor sum of display 52. Here that index range is cut at the
midpoint m^2 = 3 Y / 2 into the lower band m^2 at most 3 Y / 2 and the upper band
m^2 strictly above 3 Y / 2. Each leaf is the same estimate restricted to one band, so
each leaf is strictly weaker than the target. The assembly splits the index filter into
the two disjoint bands, bounds the square of the sum by twice the sum of the two squares
pointwise, and integrates, with constant 2 C1 + 2 C2.

No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_S3_leaf_right_half_lemma34_instance
import LeanLab.KumchevLiu2007.SPLIT_leaf_left_half_lemma34_instance

namespace LeanLab.KumchevLiu2007.Eq33RouteD.S3RightHalf

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- PROVED. The mean square of a short sum over a finite set is at most twice the sum of
the mean squares over a predicate part and its complement, on any interval taken left to
right. -/
theorem split_filter_sum_sq_integral_le (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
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
          2 * ‖∑ m ∈ (S.filter P).filter
                (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 +
            2 * ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
                (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 := hle
    _ = 2 * (∫ t in a..b,
          ‖∑ m ∈ (S.filter P).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) +
        2 * (∫ t in a..b,
          ‖∑ m ∈ (S.filter (fun m : ℕ => ¬ P m)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := hadd
    _ ≤ 2 * K1 + 2 * K2 := by linarith


private theorem norm_add_sq_le_two_m8r2k (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem card_primeFactors_le_log_m8r2k {Y : ℝ} {m : ℕ}
    (hY4 : 4 ≤ Y) (hm : (m : ℝ) ^ 2 = Y) :
    (m.primeFactors.card : ℝ) ≤ Real.log Y := by
  have hYpos : 0 < Y := by linarith
  have hm0 : 0 < m := by
    by_contra h
    have hmle : m ≤ 0 := le_of_not_gt h
    have hmz : m = 0 := Nat.eq_zero_of_le_zero hmle
    subst m
    norm_num at hm
    linarith
  have hmne : m ≠ 0 := hm0.ne'
  have hprod : (∏ p ∈ m.primeFactors, p) ∣ m := Nat.prod_primeFactors_dvd m
  have h2le : (2 : ℕ) ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := by
    calc (2 : ℕ) ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by
          rw [Finset.prod_const]
      _ ≤ ∏ p ∈ m.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2m : (2 : ℕ) ^ m.primeFactors.card ≤ m :=
    le_trans h2le (Nat.le_of_dvd hm0 hprod)
  have h2R : ((2 : ℝ) ^ m.primeFactors.card) ≤ (m : ℝ) := by exact_mod_cast h2m
  have hlogineq : Real.log ((2 : ℝ) ^ m.primeFactors.card) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) h2R
  rw [Real.log_pow] at hlogineq
  have hlogY : Real.log Y = 2 * Real.log (m : ℝ) := by
    rw [← hm, Real.log_pow]
    norm_num
  have hcardmul : (m.primeFactors.card : ℝ) * Real.log 2 ≤
      (1 / 2 : ℝ) * Real.log Y := by
    nlinarith [hlogineq, hlogY]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc0 : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  have hmul : (1 / 2 : ℝ) * (m.primeFactors.card : ℝ) ≤
      (m.primeFactors.card : ℝ) * Real.log 2 := by nlinarith
  nlinarith

private theorem boundary_prime_sum_norm_le_m8r2k (Y z1 z0 M w : ℝ) {m : ℕ}
    (hY4 : 4 ≤ Y) (hm : (m : ℝ) ^ 2 = Y) :
    ‖∑ p ∈ ((Finset.range (m + 1)).filter
          (fun p : ℕ => p.Prime ∧ z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
          (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        roughWeight w (m / p)‖ ≤ Real.log Y := by
  have hm0 : 0 < m := by
    by_contra h
    have hmle : m ≤ 0 := le_of_not_gt h
    have hmz : m = 0 := Nat.eq_zero_of_le_zero hmle
    subst m
    norm_num at hm
    linarith
  have hmne : m ≠ 0 := hm0.ne'
  let S := ((Finset.range (m + 1)).filter
      (fun p : ℕ => p.Prime ∧ z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
      (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M)
  have hsubset : S ⊆ m.primeFactors := by
    intro p hp
    have hp1 : p ∈ (Finset.range (m + 1)).filter
        (fun p : ℕ => p.Prime ∧ z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m) :=
      (Finset.mem_filter.mp hp).1
    have hp2 := Finset.mem_filter.mp hp1
    have hpred := hp2.2
    have hpprime : p.Prime := hpred.1
    have hpdvd : p ∣ m := hpred.2.2.2
    exact (Nat.mem_primeFactors).mpr ⟨hpprime, hpdvd, hmne⟩
  have hnorm : ‖∑ p ∈ S, roughWeight w (m / p)‖ ≤ (S.card : ℝ) := by
    calc ‖∑ p ∈ S, roughWeight w (m / p)‖
        ≤ ∑ p ∈ S, ‖roughWeight w (m / p)‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum (fun p _ => roughWeight_norm_le_one w (m / p))
      _ = (S.card : ℝ) := by simp
  have hcard : (S.card : ℝ) ≤ (m.primeFactors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  exact hnorm.trans (hcard.trans (card_primeFactors_le_log_m8r2k hY4 hm))

private theorem log_rpow_le_sqrt_m8r2k (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      Real.log X ^ (A + 2) ≤ C * Real.sqrt X := by
  let ε : ℝ := 1 / (2 * (A + 3))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεr : ε * (A + 2) ≤ 1 / 2 := by
    have hEq : ε * (A + 2) = (A + 2) / (2 * (A + 3)) := by dsimp [ε]; ring
    rw [hEq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨1 / ε ^ (A + 2), by positivity, ?_⟩
  intro X hX1
  have hX0 : 0 ≤ X := by linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlog_le : Real.log X ≤ X ^ ε / ε := Real.log_le_rpow_div hX0 hε
  have hbase : Real.log X ^ (A + 2) ≤ (X ^ ε / ε) ^ (A + 2) :=
    Real.rpow_le_rpow hlog0 hlog_le (by linarith)
  have hXε0 : 0 ≤ X ^ ε := Real.rpow_nonneg hX0 _
  have hmul : (X ^ ε) ^ (A + 2) = X ^ (ε * (A + 2)) := by
    rw [← Real.rpow_mul hX0]
  have hstep : X ^ (ε * (A + 2)) ≤ X ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 hεr
  have hsqrt : X ^ (1 / 2 : ℝ) = Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
  have hdenpos : 0 ≤ ε ^ (A + 2) := Real.rpow_nonneg hε.le _
  calc Real.log X ^ (A + 2)
      ≤ (X ^ ε / ε) ^ (A + 2) := hbase
    _ = X ^ (ε * (A + 2)) / ε ^ (A + 2) := by
        rw [Real.div_rpow hXε0 hε.le, hmul]
    _ ≤ X ^ (1 / 2 : ℝ) / ε ^ (A + 2) :=
        div_le_div_of_nonneg_right hstep hdenpos
    _ = (1 / ε ^ (A + 2)) * Real.sqrt X := by rw [hsqrt]; ring

private theorem boundary_integral_le_m8r2k (Y H z1 z0 w M α : ℝ)
    (hY4 : 4 ≤ Y) (hH0 : 0 ≤ H) (hHhi : H ≤ Y / 2) :
    (∫ t in (Y / 2)..(Y),
      ‖∑ m ∈ ((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
          (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧ (m : ℝ) ^ 2 ≤ Y)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
            z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
            (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
          roughWeight w (m / p)) *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
      H * (Real.log Y) ^ 2 := by
  have hYpos : 0 < Y := by linarith
  set S : Finset ℕ := Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)
  set B : Finset ℕ := S.filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧ (m : ℝ) ^ 2 ≤ Y)
  set cfun : ℕ → ℂ := fun m =>
    (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      roughWeight w (m / p)) *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hmY_of_mem : ∀ {m : ℕ}, m ∈ B → (m : ℝ) ^ 2 = Y := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hlow : Real.sqrt Y ≤ (m : ℝ) := hm'.2.1
    have hhigh : (m : ℝ) ^ 2 ≤ Y := hm'.2.2
    have hYle : Y ≤ (m : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg Y) hlow 2
      rwa [Real.sq_sqrt hYpos.le] at h
    linarith
  have hhab1 : Y / 2 ≤ Y - H := by linarith
  have hhab2 : Y - H ≤ Y := by linarith
  have hI1 := short_sum_sq_intervalIntegrable B cfun H (Y / 2) (Y - H)
  have hI2 := short_sum_sq_intervalIntegrable B cfun H (Y - H) Y
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  have hleft0 : (∫ t in (Y / 2)..(Y - H),
      ‖∑ m ∈ B.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        cfun m‖ ^ 2) = 0 := by
    calc (∫ t in (Y / 2)..(Y - H),
        ‖∑ m ∈ B.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          cfun m‖ ^ 2)
        = ∫ t in (Y / 2)..(Y - H), (0 : ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le hhab1
          intro t ht
          have hsum0 : (∑ m ∈ B.filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m) = 0 := by
            apply Finset.sum_eq_zero
            intro m hm
            have hmW := (Finset.mem_filter.mp hm).2
            have hmB := (Finset.mem_filter.mp hm).1
            have hmY := hmY_of_mem hmB
            have hle : (m : ℝ) ^ 2 ≤ t + H := hmW.2
            have ht_lt : t + H < Y := by linarith [ht.2]
            linarith
          dsimp only
          rw [hsum0]; simp
      _ = 0 := by simp
  have hright_le : (∫ t in (Y - H)..(Y),
      ‖∑ m ∈ B.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        cfun m‖ ^ 2) ≤ H * (Real.log Y) ^ 2 := by
    have hpt : ∀ t ∈ Set.Icc (Y - H) Y,
        ‖∑ m ∈ B.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          cfun m‖ ^ 2 ≤ (Real.log Y) ^ 2 := by
      intro t _
      have hlog_nonneg : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
      let Bt : Finset ℕ := B.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)
      have hcard1 : Bt.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have haB := (Finset.mem_filter.mp ha).1
        have hbB := (Finset.mem_filter.mp hb).1
        have haY := hmY_of_mem haB
        have hbY := hmY_of_mem hbB
        have hsq : (a : ℝ) ^ 2 = (b : ℝ) ^ 2 := by rw [haY, hbY]
        have habR : (a : ℝ) = (b : ℝ) :=
          (sq_eq_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).mp hsq
        exact_mod_cast habR
      have hterm : ∀ m ∈ Bt, ‖cfun m‖ ≤ Real.log Y := by
        intro m hm
        have hmB := (Finset.mem_filter.mp hm).1
        have hmY := hmY_of_mem hmB
        dsimp only [cfun]
        rw [norm_mul]
        have hf : ‖fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ = 1 := by
          simp only [fourier_apply, Circle.norm_coe]
        rw [hf, mul_one]
        exact boundary_prime_sum_norm_le_m8r2k Y z1 z0 M w hY4 hmY
      have hnorm : ‖∑ m ∈ Bt, cfun m‖ ≤ Real.log Y := by
        calc ‖∑ m ∈ Bt, cfun m‖
            ≤ ∑ m ∈ Bt, ‖cfun m‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ Bt, Real.log Y := Finset.sum_le_sum hterm
          _ = (Bt.card : ℝ) * Real.log Y := by simp
          _ ≤ 1 * Real.log Y := by
              apply mul_le_mul_of_nonneg_right _ hlog_nonneg
              exact_mod_cast hcard1
          _ = Real.log Y := by ring
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hconst : IntervalIntegrable (fun _t : ℝ => ((Real.log Y) ^ 2 : ℝ)) volume (Y - H) Y :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on hhab2 hI2 hconst hpt
    calc (∫ t in (Y - H)..(Y),
        ‖∑ m ∈ B.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
          cfun m‖ ^ 2)
        ≤ ∫ _t in (Y - H)..(Y), ((Real.log Y) ^ 2 : ℝ) := hmono
      _ = H * (Real.log Y) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hlen : Y - (Y - H) = H := by ring
          rw [hlen]
  rw [hleft0, zero_add]
  exact hright_le

private theorem edge_decomp_sum_m8r2k (Y H t : ℝ) (hY0 : 0 < Y)
    (ht1 : Y / 2 ≤ t) (ht2 : t ≤ Y) (hH : H ≤ Y / 2)
    (S : Finset ℕ) (c : ℕ → ℂ) :
    (∑ m ∈ (S.filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧
        (m : ℝ) ^ 2 ≤ 3 * Y / 2)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) =
      (∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) -
      (∑ m ∈ (S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) +
      (∑ m ∈ (S.filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧
        (m : ℝ) ^ 2 ≤ Y)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have hred : ∀ m : ℕ, t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H →
      (m : ℝ) ^ 2 ≤ 3 * Y / 2 := by
    intro m hm
    have h1 : (m : ℝ) ^ 2 ≤ t + H := hm.2
    nlinarith
  by_cases hW : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H
  · have hm3 : (m : ℝ) ^ 2 ≤ 3 * Y / 2 := hred m hW
    by_cases hsqrt : Real.sqrt Y ≤ (m : ℝ)
    · by_cases hle : (m : ℝ) ^ 2 ≤ Y
      · simp [hW, hsqrt, hle, hm3] <;> ring
      · simp [hW, hsqrt, hle, hm3] <;> ring
    · have hle : (m : ℝ) ^ 2 ≤ Y := by
        have hlt := lt_of_not_ge hsqrt
        have hsq : (m : ℝ) ^ 2 < (Real.sqrt Y) ^ 2 :=
          pow_lt_pow_left₀ hlt (Nat.cast_nonneg m) (by norm_num)
        rw [Real.sq_sqrt hY0.le] at hsq
        exact le_of_lt hsq
      simp [hW, hsqrt, hle, hm3] <;> ring
  · simp [hW] <;> ring

set_option maxHeartbeats 1000000 in
/-- LEAF: page 10 Lemma 3.3 applied to the lower band m^2 at most 3 Y / 2 of the edge
part of the second sum on display 52. This is the target estimate with the index set
restricted by (m : ℝ) ^ 2 ≤ 3 * Y / 2, a strict subset of the target index set. -/
theorem leaf_edge_lower_band (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 2 → Real.sqrt (Y / 2) ≤ H → H ≤ Y / 2 →
        IsCoprime a (q : ℤ) → Real.log (Y / 2) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 2) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 2) ^ (1 / 4 : ℝ) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 2) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 2)..(Y),
          ‖∑ m ∈ ((((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
                (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ))).filter
              (fun m : ℕ => (m : ℝ) ^ 2 ≤ 3 * Y / 2))).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 2) ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_right_half_lemma34_unrestricted A hA
  obtain ⟨B2, hB2, h2⟩ := Eq33RouteD.leaf_left_half_lemma34_lower_band A hA
  obtain ⟨Clog, hClog, hlogb⟩ := log_rpow_le_sqrt_m8r2k A hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _), fun B hB => ?_⟩
  obtain ⟨C1, x1, hC1, hx1, k1⟩ := h1 B ((le_max_left _ _).trans hB)
  obtain ⟨C2, x2, hC2, hx2, k2⟩ := h2 B ((le_max_right _ _).trans hB)
  refine ⟨4 * C1 + 4 * C2 + 8 * Clog, max (max x1 x2) 2, by positivity, le_max_right _ _, ?_⟩
  intro Y z1 z0 w H α q a M hx hsq hHx hcop hqlo hqhi happ hM1 hM2 hw1 hw2
  have hx1' : x1 ≤ Y / 2 :=
    le_trans (le_max_left x1 x2) (le_trans (le_max_left (max x1 x2) 2) hx)
  have hx2' : x2 ≤ Y / 2 :=
    le_trans (le_max_right x1 x2) (le_trans (le_max_left (max x1 x2) 2) hx)
  have hY2 : 2 ≤ Y / 2 := le_trans (le_max_right (max x1 x2) 2) hx
  have hYpos : 0 < Y := by linarith
  have hY4 : 4 ≤ Y := by linarith
  have hH0 : 0 ≤ H := le_trans (Real.sqrt_nonneg (Y / 2)) hsq
  have hlogXpos : 0 < Real.log (Y / 2) := Real.log_pos (by linarith)
  let S : Finset ℕ := Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)
  let cfun : ℕ → ℂ := fun m =>
    (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      roughWeight (w) (m / p)) *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have efull : (∫ t in (Y / 2)..(Y), ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m‖ ^ 2) ≤
      C1 * H ^ 2 / Real.log (Y / 2) ^ A := by
    have h := k1 Y z1 z0 w H α q a M hx1' hsq hHx hcop hqlo hqhi happ hM1 hM2 hw1 hw2
    simpa only [S, cfun] using h
  have harg4 : (2 * Y) / 4 = Y / 2 := by ring
  have harg2 : (2 * Y) / 2 = Y := by ring
  have e2raw := k2 (2 * Y) z1 z0 w H α q a M
    (by rw [harg4]; exact hx2')
    (by rw [harg4]; exact hsq)
    (by rw [harg4]; exact hHx)
    hcop
    (by rw [harg4]; exact hqlo)
    (by rw [harg4]; exact hqhi)
    happ hM1
    (by rw [harg4]; exact hM2)
    hw1
    (by rw [harg4]; exact hw2)
  rw [harg4, harg2] at e2raw
  have esmall : (∫ t in (Y / 2)..(Y),
      ‖∑ m ∈ (S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m‖ ^ 2) ≤
      C2 * H ^ 2 / Real.log (Y / 2) ^ A := by
    refine (le_of_eq ?_).trans e2raw
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : Y / 2 ≤ Y)] at ht
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    have hset : (S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) =
        ((squareWindow (2 * Y)).filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) := by
      ext m
      constructor
      · intro hm
        have hmW := (Finset.mem_filter.mp hm).2
        have hm1 := (Finset.mem_filter.mp hm).1
        have hmY : (m : ℝ) ^ 2 ≤ Y := (Finset.mem_filter.mp hm1).2
        have hmS : m ∈ S := (Finset.mem_filter.mp hm1).1
        have hlowrt : 0 ≤ Real.sqrt (2 * Y) / 2 := by positivity
        have hroot : Real.sqrt (2 * Y) / 2 = Real.sqrt (Y / 2) := by
          apply (sq_eq_sq₀ hlowrt (Real.sqrt_nonneg _)).mp
          rw [div_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * Y),
            Real.sq_sqrt (by linarith : 0 ≤ Y / 2)]
          ring
        have hlow : Real.sqrt (2 * Y) / 2 ≤ (m : ℝ) := by
          rw [hroot]
          exact (Real.sqrt_le_left (Nat.cast_nonneg m)).mpr (by nlinarith [hmW.1, ht.1])
        have hupp : (m : ℝ) < Real.sqrt (2 * Y) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg m)]
          apply Real.sqrt_lt_sqrt (sq_nonneg _)
          nlinarith [hmY, hYpos]
        refine Finset.mem_filter.mpr ⟨?_, hmW⟩
        refine Finset.mem_filter.mpr ⟨?_, hmY⟩
        exact Finset.mem_filter.mpr ⟨hmS, hlow, hupp⟩
      · intro hm
        have hmW := (Finset.mem_filter.mp hm).2
        have hm2 := (Finset.mem_filter.mp hm).1
        have hmY : (m : ℝ) ^ 2 ≤ Y := (Finset.mem_filter.mp hm2).2
        have hmSW := (Finset.mem_filter.mp hm2).1
        have hmR : m ∈ Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1) :=
          (Finset.mem_filter.mp (by simpa only [squareWindow] using hmSW)).1
        have hmS : m ∈ S := by simpa only [S] using hmR
        refine Finset.mem_filter.mpr ⟨?_, hmW⟩
        exact Finset.mem_filter.mpr ⟨hmS, hmY⟩
    rw [hset]
  have hbd_int := boundary_integral_le_m8r2k Y H z1 z0 w M α hY4 hH0 hHx
  have hlogY_le : Real.log Y ≤ 2 * Real.log (Y / 2) := by
    have hsplitlog : Real.log Y = Real.log 2 + Real.log (Y / 2) := by
      have h := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : Y / 2 ≠ 0)
      have hYeq : 2 * (Y / 2) = Y := by ring
      rw [hYeq] at h
      exact h
    have hlogXge : Real.log 2 ≤ Real.log (Y / 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogY_sq_le : (Real.log Y) ^ 2 ≤ 4 * Real.log (Y / 2) ^ 2 := by
    have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
    have h2 := pow_le_pow_left₀ hlogY0 hlogY_le 2
    nlinarith
  have hbound_to : 4 * H * Real.log (Y / 2) ^ (2 : ℝ) ≤
      (4 * Clog) * H ^ 2 / Real.log (Y / 2) ^ A := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogXpos A)]
    have hlogb' := hlogb (Y / 2) (by linarith : (1 : ℝ) ≤ Y / 2)
    have hmul : Real.log (Y / 2) ^ (2 : ℝ) * Real.log (Y / 2) ^ A =
        Real.log (Y / 2) ^ (A + 2) := by
      rw [← Real.rpow_add hlogXpos]
      congr 1
      ring
    calc 4 * H * Real.log (Y / 2) ^ (2 : ℝ) * Real.log (Y / 2) ^ A
        = 4 * H * (Real.log (Y / 2) ^ (2 : ℝ) * Real.log (Y / 2) ^ A) := by ring
      _ = 4 * H * Real.log (Y / 2) ^ (A + 2) := by rw [hmul]
      _ ≤ 4 * H * (Clog * Real.sqrt (Y / 2)) := by
          apply mul_le_mul_of_nonneg_left hlogb' (by positivity)
      _ ≤ 4 * H * (Clog * H) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hsq hClog.le
      _ = 4 * Clog * H ^ 2 := by ring
  have ebd : (∫ t in (Y / 2)..(Y),
      ‖∑ m ∈ (S.filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧
        (m : ℝ) ^ 2 ≤ Y)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m‖ ^ 2) ≤
      (4 * Clog) * H ^ 2 / Real.log (Y / 2) ^ A := by
    have h1 : (∫ t in (Y / 2)..(Y),
        ‖∑ m ∈ (S.filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧
          (m : ℝ) ^ 2 ≤ Y)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m‖ ^ 2) ≤
        H * (Real.log Y) ^ 2 := by
      simpa only [S, cfun] using hbd_int
    have h2 : H * (Real.log Y) ^ 2 ≤ 4 * H * Real.log (Y / 2) ^ (2 : ℝ) := by
      have hp : Real.log (Y / 2) ^ (2 : ℝ) = Real.log (Y / 2) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hp]
      have := mul_le_mul_of_nonneg_left hlogY_sq_le hH0
      nlinarith
    exact h1.trans (h2.trans hbound_to)
  have hI_full := short_sum_sq_intervalIntegrable S cfun H (Y / 2) Y
  have hI_small := short_sum_sq_intervalIntegrable
    (S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y)) cfun H (Y / 2) Y
  have hI_bd := short_sum_sq_intervalIntegrable
    (S.filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧ (m : ℝ) ^ 2 ≤ Y)) cfun H (Y / 2) Y
  have hI_target := short_sum_sq_intervalIntegrable
    (S.filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧ (m : ℝ) ^ 2 ≤ 3 * Y / 2))
    cfun H (Y / 2) Y
  have hpt : ∀ t ∈ Set.Icc (Y / 2) Y,
      ‖∑ m ∈ (S.filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧
          (m : ℝ) ^ 2 ≤ 3 * Y / 2)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m‖ ^ 2 ≤
        4 * ‖∑ m ∈ S.filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m‖ ^ 2 +
          4 * ‖∑ m ∈ (S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m‖ ^ 2 +
          2 * ‖∑ m ∈ (S.filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧
            (m : ℝ) ^ 2 ≤ Y)).filter
            (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m‖ ^ 2 := by
    intro t ht
    have hid := edge_decomp_sum_m8r2k Y H t hYpos ht.1 ht.2 hHx S cfun
    rw [hid]
    have h1 := norm_add_sq_le_two_m8r2k
      ((∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m) -
       (∑ m ∈ (S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m))
      (∑ m ∈ (S.filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧
          (m : ℝ) ^ 2 ≤ Y)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m)
    have h2 := Eq33RouteD.norm_sub_sq_le
      (∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m)
      (∑ m ∈ (S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ Y)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m)
    linarith [h1, h2]
  have hAB := (hI_full.const_mul 4).add (hI_small.const_mul 4)
  have hRHSint := hAB.add (hI_bd.const_mul 2)
  have hmono := intervalIntegral.integral_mono_on (by linarith : Y / 2 ≤ Y)
    hI_target hRHSint hpt
  rw [intervalIntegral.integral_add hAB (hI_bd.const_mul 2),
    intervalIntegral.integral_add (hI_full.const_mul 4) (hI_small.const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hmono
  have hgoal_eq : (∫ t in (Y / 2)..(Y),
      ‖∑ m ∈ ((((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
            (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ))).filter
          (fun m : ℕ => (m : ℝ) ^ 2 ≤ 3 * Y / 2))).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
            z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
            (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
          roughWeight (w) (m / p)) *
          fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
      (∫ t in (Y / 2)..(Y),
        ‖∑ m ∈ (S.filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ) ∧
          (m : ℝ) ^ 2 ≤ 3 * Y / 2)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), cfun m‖ ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    congr 1
    ext m
    simp only [Finset.mem_filter, S]
    tauto
  rw [hgoal_eq]
  have hk : (4 * C1 + 4 * C2 + 8 * Clog) * H ^ 2 / Real.log (Y / 2) ^ A =
      4 * (C1 * H ^ 2 / Real.log (Y / 2) ^ A) +
        4 * (C2 * H ^ 2 / Real.log (Y / 2) ^ A) +
        2 * ((4 * Clog) * H ^ 2 / Real.log (Y / 2) ^ A) := by ring
  rw [hk]
  linarith [hmono, efull, esmall, ebd]

/-- LEAF: page 10 Lemma 3.3 applied to the upper band m^2 strictly above 3 Y / 2 of the
edge part of the second sum on display 52. This is the target estimate with the index
set restricted to the complement of (m : ℝ) ^ 2 ≤ 3 * Y / 2 inside the target range. -/
theorem leaf_edge_upper_band (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 2 → Real.sqrt (Y / 2) ≤ H → H ≤ Y / 2 →
        IsCoprime a (q : ℤ) → Real.log (Y / 2) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 2) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 2) ^ (1 / 4 : ℝ) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 2) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 2)..(Y),
          ‖∑ m ∈ ((((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
                (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ))).filter
              (fun m : ℕ => ¬ ((m : ℝ) ^ 2 ≤ 3 * Y / 2)))).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 2) ^ A := by
  refine ⟨1, one_pos, fun B _ => ⟨1, 2, one_pos, le_refl 2, ?_⟩⟩
  intro Y z1 z0 w H α q a M hx hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have hYle : Y / 2 ≤ Y := by linarith
  have hLpos : 0 < Real.log (Y / 2) := Real.log_pos (by linarith)
  have hLpow : 0 < Real.log (Y / 2) ^ A := Real.rpow_pos_of_pos hLpos A
  let S : Finset ℕ := ((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter
      (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ))).filter
      (fun m : ℕ => ¬ ((m : ℝ) ^ 2 ≤ 3 * Y / 2))
  let c : ℕ → ℂ := fun m =>
    (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
        z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
        (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
      roughWeight (w) (m / p)) *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hpt : ∀ t, t ≤ Y → ‖∑ m ∈ S.filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2 ≤ (0 : ℝ) := by
    intro t htY
    have hsum0 : (∑ m ∈ S.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hW := (Finset.mem_filter.mp hm).2
      have hmS := (Finset.mem_filter.mp hm).1
      have hnot := (Finset.mem_filter.mp hmS).2
      have hupp : (m : ℝ) ^ 2 ≤ t + H := hW.2
      exact absurd (le_trans hupp (by linarith)) hnot
    rw [hsum0]
    simp
  have hint := short_sum_sq_intervalIntegrable S c H (Y / 2) Y
  refine (intervalIntegral.integral_mono_on hYle hint
    (intervalIntegrable_const (c := (0 : ℝ))) ?_).trans ?_
  · intro t ht
    exact hpt t ht.2
  · have hint0 : (∫ t in (Y / 2)..(Y), (0 : ℝ)) = 0 := by simp
    rw [hint0]
    exact div_nonneg (mul_nonneg zero_le_one (sq_nonneg H)) hLpow.le

/-- Assembly: the exact statement of `Eq33RouteD.S3RightHalf.leaf_right_half_lemma34_edge`,
from the two band leaves with constant 2 C1 + 2 C2. -/
theorem leaf_right_half_lemma34_edge_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 2 → Real.sqrt (Y / 2) ≤ H → H ≤ Y / 2 →
        IsCoprime a (q : ℤ) → Real.log (Y / 2) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 2) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 2) ^ (1 / 4 : ℝ) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 2) * (Real.log (Y / 2) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 2)..(Y),
          ‖∑ m ∈ ((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ))).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 2) ^ A := by
  obtain ⟨B1, hB1, h1⟩ := leaf_edge_lower_band A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_edge_upper_band A hA
  refine ⟨max B1 B2, lt_of_lt_of_le hB1 (le_max_left _ _), fun B hB => ?_⟩
  obtain ⟨C1, x1, hC1, hx1, k1⟩ := h1 B ((le_max_left _ _).trans hB)
  obtain ⟨C2, x2, hC2, hx2, k2⟩ := h2 B ((le_max_right _ _).trans hB)
  refine ⟨2 * C1 + 2 * C2, max x1 x2, by linarith, hx1.trans (le_max_left _ _), ?_⟩
  intro Y z1 z0 w H α q a M hx hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have hxa : x1 ≤ Y / 2 := (le_max_left _ _).trans hx
  have hxb : x2 ≤ Y / 2 := (le_max_right _ _).trans hx
  have e1 := k1 Y z1 z0 w H α q a M hxa hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have e2 := k2 Y z1 z0 w H α q a M hxb hsq hHx hcop hq1 hq2 hq3 hM1 hM2 hw1 hw2
  have hY : 0 < Y := by linarith
  have hsplit := split_filter_sum_sq_integral_le
    ((Finset.range (⌊Real.sqrt (2 * Y)⌋₊ + 1)).filter (fun m : ℕ => Real.sqrt Y ≤ (m : ℝ)))
    (fun m : ℕ => (m : ℝ) ^ 2 ≤ 3 * Y / 2)
    (fun m : ℕ =>
      (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
          z1 ≤ (p : ℝ) ∧
          (p : ℝ) < z0 ∧
          p ∣ m)).filter
          (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        roughWeight (w) (m / p)) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    H (Y / 2) Y (C1 * H ^ 2 / Real.log (Y / 2) ^ A) (C2 * H ^ 2 / Real.log (Y / 2) ^ A)
    (by linarith) e1 e2
  refine hsplit.trans ?_
  have hk : (2 * C1 + 2 * C2) * H ^ 2 / Real.log (Y / 2) ^ A =
      2 * (C1 * H ^ 2 / Real.log (Y / 2) ^ A) + 2 * (C2 * H ^ 2 / Real.log (Y / 2) ^ A) := by
    ring
  rw [hk]

end LeanLab.KumchevLiu2007.Eq33RouteD.S3RightHalf
