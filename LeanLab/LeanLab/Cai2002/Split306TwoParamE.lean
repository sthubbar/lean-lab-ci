import LeanLab.Cai2002.Split306TwoParamD
import LeanLab.Cai2002.SieveFunctionData713

/-
Split306TwoParamE: BJS Lemma 10 at s0 = 3, display 25 of arXiv 2207.09452v6 page 8,
H(s) ≤ κ_3 s h(s) for s ≥ 3 with κ_3 = 0.8349, PROVED. It closes the MEDIUM LEAF
leaf306_lemma10_kappa3_tp of Split306TwoParamD.lean, same statement.
ROUTE BURST S4 burst-20261208, KEEP GOING after units S4-01 and S4-02.
Proof: H(s) = H(a) - integral over (a, s] of h(t - 1); lower bounds of h(t - 1) by k e ^ (-t)
on the pieces 3 < t ≤ 4 (k = e), 4 < t ≤ s (k = 3 e / (s - 1)); the case s ≥ 4.26 is the
direct bound h(t - 1) ≤ 3 e e ^ (-t) / (s - 1); H(3) is H3_h25 of SieveFunctionData713.lean.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- H(a) = integral over (a, s] of h(t - 1) plus H(s), for 1 ≤ a ≤ s. Helper. -/
theorem bjsH306_split_tp306 (a s : ℝ) (ha : 1 ≤ a) (has : a ≤ s) :
    bjsH306 a = (∫ t in Set.Ioc a s, LeanLab.ChenExplicit.hSieve (t - 1)) + bjsH306 s := by
  have hi1 : MeasureTheory.IntegrableOn (fun t : ℝ => LeanLab.ChenExplicit.hSieve (t - 1))
      (Set.Ioc a s) := (leaf306_hshift_integrable a ha).mono_set Set.Ioc_subset_Ioi_self
  have hi2 := leaf306_hshift_integrable s (by linarith)
  unfold bjsH306
  rw [← Set.Ioc_union_Ioi_eq_Ioi has,
    MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi1 hi2]

/-- The integral of k e ^ (-t) over (a, s] is k (e ^ (-a) - e ^ (-s)). Helper. -/
theorem int_exp_neg_Ioc_tp306 (k a s : ℝ) (has : a ≤ s) :
    ∫ t in Set.Ioc a s, k * exp (-t) = k * (exp (-a) - exp (-s)) := by
  rw [← intervalIntegral.integral_of_le has]
  have : ∫ t in a..s, k * exp (-t) = (fun t : ℝ => -(k * exp (-t))) s -
      (fun t : ℝ => -(k * exp (-t))) a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x _
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have h2 := (h1.exp).const_mul k |>.neg
      convert h2 using 1
      ring
    · exact (continuous_const.mul (continuous_exp.comp continuous_neg)).intervalIntegrable _ _
  rw [this]; ring

/-- Lower bound of H(a) - H(s) by a pointwise lower bound of h(t - 1) on (a, s]. Helper. -/
theorem bjsH306_le_of_lower_tp306 (a s k : ℝ) (ha : 1 ≤ a) (has : a ≤ s)
    (hk : ∀ t ∈ Set.Ioc a s, k * exp (-t) ≤ LeanLab.ChenExplicit.hSieve (t - 1)) :
    bjsH306 s ≤ bjsH306 a - k * (exp (-a) - exp (-s)) := by
  have hsplit := bjsH306_split_tp306 a s ha has
  have hi1 : MeasureTheory.IntegrableOn (fun t : ℝ => LeanLab.ChenExplicit.hSieve (t - 1))
      (Set.Ioc a s) := (leaf306_hshift_integrable a ha).mono_set Set.Ioc_subset_Ioi_self
  have hle : ∫ t in Set.Ioc a s, k * exp (-t) ≤
      ∫ t in Set.Ioc a s, LeanLab.ChenExplicit.hSieve (t - 1) := by
    apply MeasureTheory.setIntegral_mono_on
    · exact (continuous_const.mul (continuous_exp.comp continuous_neg)).integrableOn_Ioc
    · exact hi1
    · exact measurableSet_Ioc
    · exact hk
  rw [int_exp_neg_Ioc_tp306 k a s has] at hle
  linarith

/-- h(t - 1) = 3 e e ^ (-t) / (t - 1) for t ≥ 4. Helper. -/
theorem hSieve_shift_formula_tp306 (t : ℝ) (ht : 4 ≤ t) :
    LeanLab.ChenExplicit.hSieve (t - 1) = 3 * exp 1 * exp (-t) / (t - 1) := by
  rw [hSieve_ge3_tp306 (t - 1) (by linarith)]
  have hE : exp (-(t - 1)) = exp 1 * exp (-t) := by rw [← Real.exp_add]; ring_nf
  rw [hE]
  have : (t - 1) ≠ 0 := by intro h; linarith
  field_simp

/-- Direct upper bound: for s ≥ 4, H(s) ≤ (3 e / (s - 1)) e ^ (-s). Helper. -/
theorem bjsH306_direct_tp306 (s : ℝ) (hs : 4 ≤ s) :
    bjsH306 s ≤ 3 * exp 1 / (s - 1) * exp (-s) := by
  unfold bjsH306
  have hs1 : 0 < s - 1 := by linarith
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => 3 * exp 1 / (s - 1) * exp (-t))
      (Set.Ioi s) := by
    have := (exp_neg_integrableOn_Ioi s (b := 1) one_pos).const_mul (3 * exp 1 / (s - 1))
    simp only [neg_one_mul] at this
    exact this
  have hle : ∫ t in Set.Ioi s, LeanLab.ChenExplicit.hSieve (t - 1) ≤
      ∫ t in Set.Ioi s, 3 * exp 1 / (s - 1) * exp (-t) := by
    apply MeasureTheory.integral_mono_of_nonneg
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      exact hSieve_nonneg306 _ (by simp at ht; linarith)
    · exact hint
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [Set.mem_Ioi] at ht
      rw [hSieve_shift_formula_tp306 t (by linarith)]
      have ht1 : 0 < t - 1 := by linarith
      have h3 : 0 ≤ 3 * exp 1 * exp (-t) := by positivity
      have : 3 * exp 1 / (s - 1) * exp (-t) = 3 * exp 1 * exp (-t) / (s - 1) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left h3 hs1 (by linarith)
  rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi] at hle
  exact hle

/-- BJS Lemma 10, display 25 at s0 = 3, page 8: H(s) ≤ 0.8349 s h(s) for s ≥ 3. PROVED, same
statement as the LEAF leaf306_lemma10_kappa3_tp of Split306TwoParamD.lean. -/
theorem lemma10_kappa3_tp_proved306 (s : ℝ) (hs : 3 ≤ s) :
    bjsH306 s ≤ 0.8349 * s * LeanLab.ChenExplicit.hSieve s := by
  have hs0 : 0 < s := by linarith
  have hss : 0.8349 * s * LeanLab.ChenExplicit.hSieve s = 2.5047 * exp (-s) := by
    rw [hSieve_ge3_tp306 s hs]; field_simp; ring
  rw [hss]
  have he_lo := Real.exp_one_gt_d9
  have he_hi := Real.exp_one_lt_d9
  have hH3 := H3_h25
  have h2 : exp (-2 : ℝ) = exp 1 * exp (-3) := by rw [← Real.exp_add]; norm_num
  have he4 : exp (-4 : ℝ) = exp (-3) * exp (-1) := by rw [← Real.exp_add]; norm_num
  have hem1 : exp (-1 : ℝ) * exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hx3 : 0 < exp (-3 : ℝ) := exp_pos _
  have hxs : 0 < exp (-s) := exp_pos _
  have hxs3 : exp (-s) ≤ exp (-3) := Real.exp_le_exp.mpr (by linarith)
  -- stage 1: 3 ≤ s ≤ 4, lower bound e * exp(-t) on (3, s]
  have stage1 : ∀ s' : ℝ, 3 ≤ s' → s' ≤ 4 →
      bjsH306 s' ≤ bjsH306 3 - exp 1 * (exp (-3) - exp (-s')) := by
    intro s' h3 h4'
    apply bjsH306_le_of_lower_tp306 3 s' _ (by norm_num) h3
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    rw [hSieve_mid_tp306 (t - 1) (by linarith) (by linarith)]
    have : exp (-(t - 1)) = exp 1 * exp (-t) := by rw [← Real.exp_add]; ring_nf
    rw [this]
  by_cases h4 : s ≤ 4
  · have := stage1 s hs h4
    have hq : exp (-2 : ℝ) - exp (-3) + 3 * exp (-3) * (1998 / 7623) =
        exp (-3) * (exp 1 - 1 + 5994 / 7623) := by rw [h2]; ring
    rw [hq] at hH3
    nlinarith [mul_pos hx3 hxs, mul_nonneg hx3.le (sub_nonneg.mpr hxs3)]
  · push Not at h4
    have hy : exp 1 * exp (-4 : ℝ) = exp (-3) := by
      rw [he4]; calc exp 1 * (exp (-3) * exp (-1)) = exp (-3) * (exp (-1) * exp 1) := by ring
        _ = exp (-3) := by rw [hem1]; ring
    have hq : exp (-2 : ℝ) - exp (-3) + 3 * exp (-3) * (1998 / 7623) =
        exp (-3) * (exp 1 - 1 + 5994 / 7623) := by rw [h2]; ring
    have hH4 : bjsH306 4 ≤ 5994 / 7623 * exp (-3) := by
      have := stage1 4 (by norm_num) le_rfl
      rw [hq] at hH3
      nlinarith
    have hs1 : 0 < s - 1 := by linarith
    by_cases h426 : s ≤ 4.26
    · -- stage 2
      set k : ℝ := 3 * exp 1 / (s - 1) with hkdef
      have hk1 : 5 / 2 ≤ k := by
        rw [hkdef, le_div_iff₀ hs1]; norm_num at h426 ⊢; nlinarith
      have hk2 : k ≤ exp 1 := by
        rw [hkdef, div_le_iff₀ hs1]
        have := exp_pos 1
        nlinarith
      have hlow := bjsH306_le_of_lower_tp306 4 s k (by norm_num) h4.le (by
        intro t ht
        obtain ⟨ht1, ht2⟩ := ht
        rw [hSieve_shift_formula_tp306 t ht1.le, hkdef]
        have ht0 : 0 < t - 1 := by linarith
        have h3 : 0 ≤ 3 * exp 1 * exp (-t) := by positivity
        have : 3 * exp 1 / (s - 1) * exp (-t) = 3 * exp 1 * exp (-t) / (s - 1) := by ring
        rw [this]
        exact div_le_div_of_nonneg_left h3 ht0 (by linarith))
      have ha : 0 < exp (-4 : ℝ) := exp_pos _
      have hxa : exp (-s) ≤ exp (-4 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hk1), mul_nonneg hxs.le (sub_nonneg.mpr hk2),
        mul_nonneg ha.le (sub_nonneg.mpr he_hi.le), mul_nonneg hxs.le (sub_nonneg.mpr hxa)]
    · -- stage 3
      push Not at h426
      have hd := bjsH306_direct_tp306 s h4.le
      have : 3 * exp 1 / (s - 1) ≤ 2.5047 := by
        rw [div_le_iff₀ hs1]; norm_num at h426 ⊢; nlinarith
      calc bjsH306 s ≤ 3 * exp 1 / (s - 1) * exp (-s) := hd
        _ ≤ 2.5047 * exp (-s) := mul_le_mul_of_nonneg_right this hxs.le

/-- The exact statement of leaf306_stieltjes_large_arith_tp, now with no sorry on its path:
the proof of leaf306_stieltjes_large_arith_tp_of_split of Split306TwoParamD.lean with the
LEAF leaf306_lemma10_kappa3_tp replaced by lemma10_kappa3_tp_proved306. PROVED. -/
theorem leaf306_stieltjes_large_arith_tp_final306 (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K)
    (hKε : K < 1 + ε) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 3 ≤ s) :
    (K - 1) * (bjsF306 (n - 1) (s - 1) +
        (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (s - 1)) +
      K / s * ∫ t in Set.Ioi s, (bjsF306 (n - 1) (t - 1) +
        (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (t - 1)) ≤
    bjsF306 n s + ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve s := by
  have hint_f := fshift_integrable_tp306 (n - 1) (by omega) s hs
  have hd16 := display16_tp306 n hn s hs
  have hH := lemma10_kappa3_tp_proved306 s hs
  have h9 := hSieve_shift_le_tp306 s hs
  have hint_h := leaf306_hshift_integrable s (by linarith)
  have hs0 : 0 < s := by linarith
  have h18m : bjsF306 (n - 1) (s - 1) ≤
      2 * exp 2 * c (n - 1) ^ (n - 1 - 1) * LeanLab.ChenExplicit.hSieve (s - 1) := by
    refine h18 (n - 1) (by omega) (s - 1) ?_
    rcases Nat.even_or_odd (n - 1) with he | ho
    · exact Or.inr ⟨he, by linarith⟩
    · exact Or.inl ⟨ho, by linarith⟩
  have h18n : bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s := by
    refine h18 n (by omega) s ?_
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inr ⟨he, by linarith⟩
    · exact Or.inl ⟨ho, by linarith⟩
  have hf1 : 0 ≤ bjsF306 (n - 1) (s - 1) := by
    refine leaf306_fn_nonneg (n - 1) (s - 1) ?_
    rcases Nat.even_or_odd (n - 1) with he | ho
    · exact Or.inr ⟨he, by linarith⟩
    · exact Or.inl ⟨ho, by linarith⟩
  have hfn : 0 ≤ bjsF306 n s := by
    refine leaf306_fn_nonneg n s ?_
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inr ⟨he, by linarith⟩
    · exact Or.inl ⟨ho, by linarith⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := by omega
  rw [e1] at hint_f hd16 h18m h18n hf1 ⊢
  rw [Nat.add_sub_cancel] at h18m
  have hτ : 0 < bjsTau306 c ε (k + 1) := tau_pos_tp306 c hc ε hε.le k
  -- display 31: ξ_3 is in both maxima
  have hτn : bjsTau306 c ε (k + 1) *
      bjsXi306 (4 * exp 1 / 3) 0.8349 ε (c (k + 1) ^ k) (c (k + 2) ^ (k + 1))
        (bjsTau306 c ε (k + 1)) ≤ bjsTau306 c ε (k + 2) := by
    simp only [bjsTau306]
    split_ifs with he
    · exact mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right _ _)) hτ.le
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hτ.le
  set E := exp 2 with hE
  set h0 := LeanLab.ChenExplicit.hSieve s with hh0
  set h1 := LeanLab.ChenExplicit.hSieve (s - 1) with hh1
  set τ := bjsTau306 c ε (k + 1) with hτdef
  set τn := bjsTau306 c ε (k + 2) with hτndef
  set f1 := bjsF306 (k + 1) (s - 1) with hf1def
  set fn := bjsF306 (k + 2) s with hfndef
  set Ih := bjsH306 s with hIhdef
  set cp := c (k + 1) ^ k with hcp
  set cc := c (k + 2) ^ (k + 1) with hcc
  have hE0 : 0 < E := exp_pos _
  have hh00 : 0 ≤ h0 := hSieve_nonneg306 s (by linarith)
  have hh10 : 0 ≤ h1 := hSieve_nonneg306 (s - 1) (by linarith)
  have hB : 0 ≤ ε * τ * E := mul_nonneg (mul_nonneg hε.le hτ.le) hE0.le
  have hV0 : 0 < K - 1 := by linarith
  have hVε : K - 1 ≤ ε := by linarith
  have hγ0 : 0 < 4 * exp 1 / 3 := by positivity
  have hcp0 : 0 ≤ cp := (pow_pos (hc (k + 1)) k).le
  have hcc0 : 0 ≤ cc := (pow_pos (hc (k + 2)) (k + 1)).le
  have hIh : Ih = ∫ t in Set.Ioi s, LeanLab.ChenExplicit.hSieve (t - 1) := rfl
  -- the integral
  have hI : ∫ t in Set.Ioi s, (bjsF306 (k + 1) (t - 1) + (ε * τ * E) *
      LeanLab.ChenExplicit.hSieve (t - 1)) = s * fn + (ε * τ * E) * Ih := by
    rw [MeasureTheory.integral_add hint_f (hint_h.const_mul _), MeasureTheory.integral_const_mul,
      hd16, hIh]
  rw [hI]
  -- term by term
  have T1 : (K - 1) * f1 ≤ ε * (2 * E * cp * ((4 * exp 1 / 3) * h0)) := by
    have a1 : f1 ≤ 2 * E * cp * ((4 * exp 1 / 3) * h0) :=
      h18m.trans (mul_le_mul_of_nonneg_left h9 (by positivity))
    exact (mul_le_mul hVε a1 hf1 hε.le).trans' le_rfl
  have T2 : (K - 1) * ((ε * τ * E) * h1) ≤ ε * ((ε * τ * E) * ((4 * exp 1 / 3) * h0)) :=
    mul_le_mul hVε (mul_le_mul_of_nonneg_left h9 hB) (mul_nonneg hB hh10) hε.le
  have T3 : K * fn ≤ fn + ε * (2 * E * cc * h0) := by
    have : (K - 1) * fn ≤ ε * (2 * E * cc * h0) := mul_le_mul hVε h18n hfn hε.le
    linarith
  have T4 : K / s * ((ε * τ * E) * Ih) ≤ (1 + ε) * ((ε * τ * E) * (0.8349 * h0)) := by
    have a1 : (ε * τ * E) * Ih ≤ (ε * τ * E) * (0.8349 * s * h0) :=
      mul_le_mul_of_nonneg_left hH hB
    have a2 : K / s * ((ε * τ * E) * Ih) ≤ K / s * ((ε * τ * E) * (0.8349 * s * h0)) :=
      mul_le_mul_of_nonneg_left a1 (by positivity)
    have a3 : K / s * ((ε * τ * E) * (0.8349 * s * h0)) = K * ((ε * τ * E) * (0.8349 * h0)) := by
      field_simp
    have a4 : 0 ≤ (ε * τ * E) * (0.8349 * h0) := by positivity
    calc K / s * ((ε * τ * E) * Ih) ≤ K * ((ε * τ * E) * (0.8349 * h0)) := a3 ▸ a2
      _ ≤ (1 + ε) * ((ε * τ * E) * (0.8349 * h0)) := mul_le_mul_of_nonneg_right hKε.le a4
  have hxi : τ * bjsXi306 (4 * exp 1 / 3) 0.8349 ε cp cc τ =
      τ * 0.8349 + τ * ((4 * exp 1 / 3) + 0.8349) * ε + 2 * (4 * exp 1 / 3) * cp + 2 * cc := by
    unfold bjsXi306; field_simp
  have hmain : ε * (2 * E * cp * ((4 * exp 1 / 3) * h0)) +
      ε * ((ε * τ * E) * ((4 * exp 1 / 3) * h0)) + ε * (2 * E * cc * h0) +
      (1 + ε) * ((ε * τ * E) * (0.8349 * h0)) =
      (ε * E * h0) * (τ * bjsXi306 (4 * exp 1 / 3) 0.8349 ε cp cc τ) := by
    rw [hxi]; ring
  have hfin : (ε * E * h0) * (τ * bjsXi306 (4 * exp 1 / 3) 0.8349 ε cp cc τ) ≤
      ε * τn * E * h0 := by
    have := mul_le_mul_of_nonneg_left hτn (show 0 ≤ ε * E * h0 by positivity)
    nlinarith [this]
  have hK : K / s * (s * fn) = K * fn := by field_simp
  have hsplit : K / s * (s * fn + (ε * τ * E) * Ih) =
      K * fn + K / s * ((ε * τ * E) * Ih) := by rw [mul_add, hK]
  rw [hsplit, mul_add]
  linarith [T1, T2, T3, T4, hmain, hfin]

/-- Checks, not new statements: same types as the LEAFs they close. -/
example : (type_of% @leaf306_lemma10_kappa3_tp) = (type_of% @lemma10_kappa3_tp_proved306) := rfl

example : (type_of% @leaf306_stieltjes_large_arith_tp) =
    (type_of% @leaf306_stieltjes_large_arith_tp_final306) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.lemma10_kappa3_tp_proved306
#print axioms LeanLab.Cai2002.leaf306_stieltjes_large_arith_tp_final306
