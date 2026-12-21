import LeanLab.BHP1997.DecompF9758
import LeanLab.BHP1997.SPLIT_prime_count_interval_log_saving

/-!
P0069 page 53. Concrete counterexamples to the auxiliary interval statements
in the laboratory decomposition of the deleted fourth-prime count. The
verified inner count uses disjoint open cells and handles endpoints separately.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Upper312Route

open Classical MeasureTheory DecompC165d

/-- A specific positive x for the fourth-prime interval witness. -/
private noncomputable def cofactorAuditX : ℝ :=
  (3587705 : ℝ) ^ (1 / (11 / 20 + (1 / 10 ^ 8 : ℝ)))

/-- The concrete witness has scale 3587705, so the cutoff 3913860 lies in the
required dyadic range. -/
private theorem cofactor_audit_scale :
    0 < cofactorAuditX ∧
      cofactorAuditX ^ (11 / 20 + (1 / 10 ^ 8 : ℝ)) = 3587705 ∧
      cofactorAuditX ^ (11 / 20 + (1 / 10 ^ 8 : ℝ)) ≤ (3913860 : ℝ) ∧
      (3913860 : ℝ) ≤ 2 * cofactorAuditX ^ (11 / 20 + (1 / 10 ^ 8 : ℝ)) := by
  have hY : cofactorAuditX ^ (11 / 20 + (1 / 10 ^ 8 : ℝ)) = 3587705 := by
    unfold cofactorAuditX
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3587705)]
    norm_num
  refine ⟨Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3587705) _, hY, ?_⟩
  rw [hY]
  norm_num

/-- Page 53. For the three fixed primes 43, 41 and 37 at the concrete scale,
the admissible cofactor interval is exactly the interval above 55 through 60. -/
private theorem cofactor_audit_region (v : ℝ) :
    s219fAdm (1 / 10 ^ 8 : ℝ) cofactorAuditX 3913860 43 41 37 v ↔
      v ∈ Set.Ioc (55 : ℝ) 60 := by
  let ε : ℝ := 1 / 10 ^ 8
  let m : ℝ := 43 * 41 * 37 * v
  have hY := cofactor_audit_scale.2.1
  unfold s219fAdm
  rw [hY]
  change (3587705 < m ∧ m ≤ 3913860 ∧ m ^ upperC1 ε ≤ 37 ∧
    (37 : ℝ) < 41 ∧ (41 : ℝ) < 43 ∧ 43 < m ^ upperC4 ε ∧
    ¬ upperPrimeCovered ε (Real.log 43 / Real.log m) (Real.log 41 / Real.log m)
      (Real.log 37 / Real.log m) ∧ (37 : ℝ) < v) ↔ _
  constructor
  · rintro ⟨hl, hu, _⟩
    dsimp [m] at hl hu
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  · intro h
    have hm0 : 3587705 < m := by dsimp [m]; linarith only [h.1]
    have hm1 : m ≤ 3913860 := by dsimp [m]; linarith only [h.2]
    have hm : 1 < m := by linarith only [hm0]
    have hc1 : upperC1 ε ≤ 1 / 8 := by norm_num [upperC1, ε]
    have hc4 : (1 / 4 : ℝ) ≤ upperC4 ε := by norm_num [upperC4, ε]
    have h3 : m ^ upperC1 ε ≤ 37 := by
      calc
        _ ≤ m ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm.le hc1
        _ ≤ ((37 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) :=
          Real.rpow_le_rpow (by linarith only [hm]) (hm1.trans (by norm_num)) (by norm_num)
        _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 37)]
          norm_num
    have h1 : 43 < m ^ upperC4 ε := by
      calc
        _ = ((43 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 43)]
          norm_num
        _ < m ^ (1 / 4 : ℝ) := Real.rpow_lt_rpow (by positivity)
          ((show (43 : ℝ) ^ (4 : ℕ) < 3587705 by norm_num).trans hm0) (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm.le hc4
    have hPow : m ^ (23 / 100 : ℝ) < 37 := by
      calc
        _ ≤ (3913860 : ℝ) ^ (23 / 100 : ℝ) :=
          Real.rpow_le_rpow (by linarith only [hm]) hm1 (by norm_num)
        _ < ((37 : ℝ) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) := by
          have heq : ((3913860 : ℝ) ^ (23 : ℕ)) ^ (1 / 100 : ℝ) =
              (3913860 : ℝ) ^ (23 / 100 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3913860)]
            norm_num
          rw [← heq]
          exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
        _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 37)]
          norm_num
    have hl : 0 < Real.log m := Real.log_pos hm
    have hc : (23 / 100 : ℝ) < Real.log 37 / Real.log m := by
      have hh := Real.log_lt_log (Real.rpow_pos_of_pos (by linarith only [hm]) _) hPow
      rw [Real.log_rpow (by linarith only [hm])] at hh
      exact (lt_div_iff₀ hl).2 hh
    let a := Real.log 43 / Real.log m
    let b := Real.log 41 / Real.log m
    let c := Real.log 37 / Real.log m
    have hab : b ≤ a := div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hl.le
    have hbc : c ≤ b := div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) hl.le
    have hc0 : (23 / 100 : ℝ) < c := hc
    have hb0 := hc0.trans_le hbc
    have ha0 := hb0.trans_le hab
    have hnot (p q : ℝ) (hq : (23 / 100 : ℝ) < q) : ¬ upperPairRegion ε p q := by
      intro h'
      have hi := h'.2.2.2.1
      dsimp [ε] at hi
      linarith only [hi, hq]
    have hcov : ¬ upperPrimeCovered ε a b c := by
      unfold upperPrimeCovered
      push Not
      refine ⟨hnot _ _ hb0, hnot _ _ ha0, hnot _ _ hc0, hnot _ _ ha0,
        hnot _ _ hc0, hnot _ _ hb0, hnot _ _ hc0, hnot _ _ ?_,
        hnot _ _ hb0, hnot _ _ ?_, hnot _ _ ha0, hnot _ _ ?_⟩ <;>
        linarith only [ha0, hb0, hc0]
    exact ⟨hm0, hm1, h3, by norm_num, by norm_num, h1, hcov, by linarith only [h.1]⟩

/-- The concrete cofactor interval contains the single prime 59. -/
private theorem cofactor_audit_prime_iff (p : ℕ) :
    p.Prime ∧ (p : ℝ) ∈ Set.Ioc (55 : ℝ) 60 ↔ p = 59 := by
  constructor
  · rintro ⟨hp, hm⟩
    have hl : 55 < p := by exact_mod_cast hm.1
    have hu : p ≤ 60 := by exact_mod_cast hm.2
    interval_cases p
    · exact False.elim ((by decide : ¬ Nat.Prime 56) hp)
    · exact False.elim ((by decide : ¬ Nat.Prime 57) hp)
    · exact False.elim ((by decide : ¬ Nat.Prime 58) hp)
    · rfl
    · exact False.elim ((by decide : ¬ Nat.Prime 60) hp)
  · rintro rfl
    exact ⟨by decide, by change (55 : ℝ) < 59 ∧ (59 : ℝ) ≤ 60; norm_num⟩

/-- The actual filtered prime set for the witness is a singleton, even though
the same admissible interval can appear twice in a list. -/
private theorem cofactor_audit_count :
    ((((Finset.range (⌊(3913860 : ℝ)⌋₊ + 1)).filter Nat.Prime).filter
      (fun p : ℕ => p ≠ 43 ∧ p ≠ 41 ∧
        s219fAdm (1 / 10 ^ 8 : ℝ) cofactorAuditX 3913860 43 41 37 p)).card : ℝ) = 1 := by
  suffices heq : (((Finset.range (⌊(3913860 : ℝ)⌋₊ + 1)).filter Nat.Prime).filter
      (fun p : ℕ => p ≠ 43 ∧ p ≠ 41 ∧
        s219fAdm (1 / 10 ^ 8 : ℝ) cofactorAuditX 3913860 43 41 37 p)) =
      {59} by rw [heq]; norm_num
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, cofactor_audit_region]
  constructor
  · rintro ⟨⟨_, hp⟩, _, _, hm⟩
    exact (cofactor_audit_prime_iff p).mp ⟨hp, hm⟩
  · rintro rfl
    obtain ⟨hprime, hmem⟩ := (cofactor_audit_prime_iff 59).mpr rfl
    exact ⟨⟨by norm_num, hprime⟩, by decide, by decide, hmem⟩

/-- The reciprocal logarithm has positive integral on a nonempty compact
interval above one. -/
private theorem cofactor_audit_log_integral_pos {a b : ℝ} (ha : 1 < a) (hab : a < b) :
    0 < ∫ w in a..b, 1 / Real.log w := by
  apply intervalIntegral.integral_pos hab
  · refine continuousOn_const.div (Real.continuousOn_log.mono ?_) (fun x hx => ?_)
    · intro x hx
      exact Set.mem_compl_singleton_iff.mpr (by linarith only [ha, hx.1])
    · exact (Real.log_pos (ha.trans_le hx.1)).ne'
  · exact fun x hx => one_div_nonneg.mpr (Real.log_nonneg (ha.trans hx.1).le)
  · exact ⟨a, ⟨le_rfl, hab.le⟩, one_div_pos.mpr (Real.log_pos ha)⟩

/-- The integral over the concrete admissible region is its single interval
integral. -/
private theorem cofactor_audit_integral :
    s219fInner (1 / 10 ^ 8 : ℝ) cofactorAuditX 3913860 43 41 37 =
      ∫ v in (55 : ℝ)..60, 1 / Real.log v := by
  unfold s219fInner
  simp_rw [cofactor_audit_region]
  calc
    _ = ∫ v in (2 : ℝ)..3913860,
        (Set.Ioc (55 : ℝ) 60).indicator (fun w : ℝ => 1 / Real.log w) v := by
      apply intervalIntegral.integral_congr
      intro v _
      dsimp only
      by_cases hv : v ∈ Set.Ioc (55 : ℝ) 60
      · rw [ite_eq_left hv, Set.indicator_of_mem hv]
      · rw [ite_eq_right hv, Set.indicator_of_notMem hv]
    _ = _ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (2 : ℝ) ≤ 3913860),
        MeasureTheory.integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (by norm_num) (by norm_num)),
        intervalIntegral.integral_of_le (by norm_num : (55 : ℝ) ≤ 60)]


/-- The auxiliary prime count statement fails when the interval list contains
the same admissible interval twice. -/
theorem s219f_prime_count_as_interval_sum_refutation :
    ¬ (type_of% @s219f_prime_count_as_interval_sum) := by
  intro h
  obtain ⟨hx, _, ht1, ht2⟩ := cofactor_audit_scale
  have hrep (v : ℝ) :
      s219fAdm (1 / 10 ^ 8 : ℝ) cofactorAuditX 3913860 43 41 37 v ↔
        ∃ iv ∈ ([(55, 60), (55, 60)] : List (ℝ × ℝ)), iv.1 < v ∧ v ≤ iv.2 := by
    rw [cofactor_audit_region]
    simp [Set.mem_Ioc]
  have hbounds (iv : ℝ × ℝ) (hi : iv ∈ ([(55, 60), (55, 60)] : List (ℝ × ℝ))) :
      iv.1 ≤ iv.2 := by
    simp at hi
    rw [hi]
    norm_num
  have hbad := h (ε := 1 / 10 ^ 8) (by norm_num) le_rfl _ _ hx ht1 ht2
    43 41 37 (by decide) (by decide) (by decide) _ hrep hbounds
  simp only [Nat.cast_ofNat] at hbad
  rw [cofactor_audit_count] at hbad
  have hN : (((Finset.Ioc (55 : ℕ) 60).filter Nat.Prime).card : ℝ) = 1 := by
    exact_mod_cast (show ((Finset.Ioc (55 : ℕ) 60).filter Nat.Prime).card = 1 by decide)
  norm_num [hN, Finset.mem_filter] at hbad

/-- The auxiliary integral statement fails when the interval list contains
the same admissible interval twice. -/
theorem s219f_inner_as_interval_integral_refutation :
    ¬ (type_of% @s219f_inner_as_interval_integral) := by
  intro h
  obtain ⟨hx, _, ht1, ht2⟩ := cofactor_audit_scale
  have hrep (v : ℝ) :
      s219fAdm (1 / 10 ^ 8 : ℝ) cofactorAuditX 3913860 43 41 37 v ↔
        ∃ iv ∈ ([(55, 60), (55, 60)] : List (ℝ × ℝ)), iv.1 < v ∧ v ≤ iv.2 := by
    rw [cofactor_audit_region]
    simp [Set.mem_Ioc]
  have hbad := h (ε := 1 / 10 ^ 8) (by norm_num) le_rfl _ _ hx ht1 ht2
    43 41 37 (by decide) (by decide) (by decide) _ hrep
  simp only [Nat.cast_ofNat] at hbad
  rw [cofactor_audit_integral] at hbad
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbad
  linarith only [hbad, cofactor_audit_log_integral_pos (a := 55) (b := 60) (by norm_num) (by norm_num)]

/-- The auxiliary interval error bound includes all positive x. The admitted
empty interval at x one half forces a nonpositive constant, whereas a
nonempty prime-free subinterval of the large witness forces a positive one. -/
theorem s219f_interval_pnt_error_refutation :
    ¬ (type_of% @s219f_interval_pnt_error) := by
  intro h
  let ε : ℝ := 1 / 10 ^ 8
  obtain ⟨C, hC⟩ := h (ε := ε) (by norm_num [ε]) le_rfl
    prime_count_interval_log_saving_proved 1 (by norm_num)
  let t₀ := (1 / 2 : ℝ) ^ (11 / 20 + ε)
  have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _
  have ht₁ : t₀ < 1 := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) (by norm_num [ε])
  have hempty (v : ℝ) : ¬ s219fAdm ε (1 / 2) t₀ 43 41 37 v := by
    intro hv
    have hprod : (43 : ℝ) * 41 * 37 * v ≤ t₀ := hv.2.1
    have hv' : (37 : ℝ) < v := hv.2.2.2.2.2.2.2
    linarith only [hprod, hv', ht₁]
  have hr₀ (v : ℝ) : s219fAdm ε (1 / 2) t₀ 43 41 37 v ↔
      ∃ iv ∈ ([(0, 0)] : List (ℝ × ℝ)), iv.1 < v ∧ v ≤ iv.2 := by
    constructor
    · exact fun hv => (hempty v hv).elim
    · rintro ⟨iv, hiv, hl, hu⟩
      have heq : iv = (0, 0) := List.mem_singleton.mp hiv
      subst iv
      exact False.elim ((not_lt_of_ge hu) hl)
  have hsmall := hC (1 / 2) t₀ (by norm_num) le_rfl (by change t₀ ≤ 2 * t₀; linarith only [ht₀])
    43 41 37 (by decide) (by decide) (by decide) [(0, 0)] hr₀ 0 0 (by simp)
  have hsmall' : 0 ≤ C * (t₀ / ((43 : ℝ) * 41 * 37)) * (Real.log (1 / 2))⁻¹ := by
    simpa [Real.rpow_neg_one] using hsmall
  have hsmallscale : t₀ / ((43 : ℝ) * 41 * 37) * (Real.log (1 / 2))⁻¹ < 0 :=
    mul_neg_of_pos_of_neg (by positivity)
      (inv_neg''.mpr (Real.log_neg (by norm_num) (by norm_num)))
  have hCnonpos : C ≤ 0 := by
    by_contra hpos
    have hneg := mul_neg_of_pos_of_neg (lt_of_not_ge hpos) hsmallscale
    linarith only [hsmall', hneg]
  obtain ⟨hx, _, ht1, ht2⟩ := cofactor_audit_scale
  have hr₁ (v : ℝ) : s219fAdm ε cofactorAuditX 3913860 43 41 37 v ↔
      ∃ iv ∈ ([(55, 56), (56, 60)] : List (ℝ × ℝ)), iv.1 < v ∧ v ≤ iv.2 := by
    change s219fAdm (1 / 10 ^ 8 : ℝ) cofactorAuditX 3913860 43 41 37 v ↔ _
    rw [cofactor_audit_region, ← Set.Ioc_union_Ioc_eq_Ioc
      (by norm_num : (55 : ℝ) ≤ 56) (by norm_num : (56 : ℝ) ≤ 60)]
    simp [Set.mem_Ioc]
  have hlarge := hC cofactorAuditX 3913860 hx ht1 ht2 43 41 37 (by decide) (by decide)
    (by decide) [(55, 56), (56, 60)] hr₁ 55 56 (by simp)
  have hN : (((Finset.Ioc ⌊(55 : ℝ)⌋₊ ⌊(56 : ℝ)⌋₊).filter Nat.Prime).card : ℝ) = 0 := by
    norm_num only [Nat.floor_ofNat]
    exact_mod_cast (show ((Finset.Ioc (55 : ℕ) 56).filter Nat.Prime).card = 0 by decide)
  have hI := cofactor_audit_log_integral_pos (a := 55) (b := 56) (by norm_num) (by norm_num)
  have hx1 : 1 < cofactorAuditX := Real.one_lt_rpow (by norm_num) (by norm_num)
  rw [hN, zero_sub, abs_neg, abs_of_pos hI] at hlarge
  exact hI.not_ge (hlarge.trans (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hCnonpos (by positivity))
    (Real.rpow_nonneg (Real.log_nonneg hx1.le) _)))

end LeanLab.BHP1997.Upper312Route
