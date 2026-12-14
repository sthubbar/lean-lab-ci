/-
Split306TwoParamD: the LEAF leaf306_stieltjes_large_arith_tp of Split306TwoParamC.lean split,
ROUTE BURST S4 burst-20261208, KEEP GOING after units S4-01 and S4-02.
Bordignon, Johnston and Starichkova, arXiv 2207.09452v6, papers/P0009.pdf, Lemma 11, displays 35
to 38, pages 11 and 12, and the closing inequality; Lemma 2.7 of the journal version.
The proof of displays 35 to 38 uses Lemma 9 for h(s - 1) ≤ γ_3 h(s), display 18, the identity of
display 16, Lemma 10 for the integral of h(t - 1) at s0 = 3, and display 31. Here
* Lemma 9 at s0 = 3, hSieve_shift_le_tp306, is PROVED, and display 16 at s ≥ 3,
  display16_tp306, is PROVED from the definition of bjsF306;
* Lemma 10 at s0 = 3 is the LEAF leaf306_lemma10_kappa3_tp, class MEDIUM, since the lab has it
  only for s0 = 2 and for display 26;
* the integrability of t ↦ f_m(t - 1) on t > s, fshift_integrable_tp306, is PROVED from
  Prove1122bContinuous8.lean;
* leaf306_stieltjes_large_arith_tp_of_split is the exact statement of
  leaf306_stieltjes_large_arith_tp, PROVED from them.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306TwoParamC
import LeanLab.Cai2002.Prove1122bContinuous8

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- h(s) = 3 e ^ (-s) / s for s ≥ 3, where hSieve switches at 3. Helper. -/
theorem hSieve_ge3_tp306 (s : ℝ) (hs : 3 ≤ s) :
    LeanLab.ChenExplicit.hSieve s = 3 * s⁻¹ * exp (-s) := by
  unfold LeanLab.ChenExplicit.hSieve
  by_cases h3 : s ≤ 3
  · have : s = 3 := le_antisymm h3 hs
    subst this
    rw [if_neg (by norm_num), if_pos le_rfl]
    have : (3 : ℝ) * 3⁻¹ = 1 := by norm_num
    rw [mul_assoc, ← mul_assoc 3 3⁻¹, this, one_mul]
  · rw [if_neg (by linarith), if_neg h3]

/-- h(x) = e ^ (-x) for 2 ≤ x ≤ 3. Helper. -/
theorem hSieve_mid_tp306 (x : ℝ) (h2 : 2 ≤ x) (h3 : x ≤ 3) :
    LeanLab.ChenExplicit.hSieve x = exp (-x) := by
  unfold LeanLab.ChenExplicit.hSieve
  by_cases hx : x ≤ 2
  · have : x = 2 := le_antisymm hx h2
    subst this; rw [if_pos le_rfl]
  · rw [if_neg hx, if_pos h3]

/-- BJS Lemma 9 at s0 = 3, display 22, page 8: h(s - 1) ≤ γ_3 h(s) with γ_3 = 4 e / 3 for
s ≥ 3. PROVED: for 3 ≤ s ≤ 4 the ratio is e s / 3, for s ≥ 4 it is e s / (s - 1). -/
theorem hSieve_shift_le_tp306 (s : ℝ) (hs : 3 ≤ s) :
    LeanLab.ChenExplicit.hSieve (s - 1) ≤ (4 * exp 1 / 3) * LeanLab.ChenExplicit.hSieve s := by
  have hs0 : 0 < s := by linarith
  have hE : exp (-(s - 1)) = exp 1 * exp (-s) := by rw [← Real.exp_add]; ring_nf
  rw [hSieve_ge3_tp306 s hs]
  have he0 : 0 < exp (-s) := exp_pos _
  have he1 : 0 < exp 1 := exp_pos _
  by_cases h4 : s ≤ 4
  · rw [hSieve_mid_tp306 (s - 1) (by linarith) (by linarith), hE]
    have : exp 1 * exp (-s) ≤ 4 * exp 1 / 3 * (3 * s⁻¹ * exp (-s)) := by
      have h1 : exp 1 * exp (-s) * s ≤ 4 * exp 1 * exp (-s) := by nlinarith [mul_pos he1 he0]
      have : 4 * exp 1 / 3 * (3 * s⁻¹ * exp (-s)) = 4 * exp 1 * exp (-s) / s := by
        field_simp
      rw [this, le_div_iff₀ hs0]; exact h1
    exact this
  · push_neg at h4
    rw [hSieve_ge3_tp306 (s - 1) (by linarith), hE]
    have hs1 : 0 < s - 1 := by linarith
    have : 3 * (s - 1)⁻¹ * (exp 1 * exp (-s)) ≤ 4 * exp 1 / 3 * (3 * s⁻¹ * exp (-s)) := by
      have e1 : 3 * (s - 1)⁻¹ * (exp 1 * exp (-s)) = 3 * exp 1 * exp (-s) / (s - 1) := by
        field_simp
      have e2 : 4 * exp 1 / 3 * (3 * s⁻¹ * exp (-s)) = 4 * exp 1 * exp (-s) / s := by
        field_simp
      rw [e1, e2, div_le_div_iff₀ hs1 hs0]
      have := mul_pos he1 he0
      nlinarith
    exact this

/-- Display 16 for s ≥ 3 and n ≥ 2: the integral of f_(n-1)(t - 1) over t > s is s f_n(s).
PROVED from the definition of bjsF306; at s = 3 and odd n the definition integrates over
t > 3, the same set. -/
theorem display16_tp306 (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 3 ≤ s) :
    ∫ t in Set.Ioi s, bjsF306 (n - 1) (t - 1) = s * bjsF306 n s := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e1 : k + 2 - 1 = k + 1 := by omega
  rw [e1]
  have hs0 : 0 < s := by linarith
  simp only [bjsF306]
  by_cases h : Odd (k + 2) ∧ s ≤ 3
  · have : s = 3 := le_antisymm h.2 hs
    subst this
    rw [if_pos h]; field_simp
  · rw [if_neg h]; field_simp


/-- LEAF: BJS Lemma 10, display 25 at s0 = 3, page 8: H(s) ≤ κ_3 s h(s) for s ≥ 3, κ_3 = 0.8349,
H(s) the integral of h(t - 1) over t > s, display 24. The lab has s0 = 2, leaf306_lemma10_25,
and display 26 only. Float check: H(s) / (s h(s)) is decreasing and equals 0.83484 at s = 3.
Class MEDIUM. -/
theorem leaf306_lemma10_kappa3_tp (s : ℝ) (hs : 3 ≤ s) :
    bjsH306 s ≤ 0.8349 * s * LeanLab.ChenExplicit.hSieve s := by
  exact bjsH306_le_kappa3_tp306 s hs

/-- For m ≥ 1 and s ≥ 3, t ↦ f_m(t - 1) is integrable over t > s, used by displays 16 and
35 to 38 to split the integral of f_(n-1)(t - 1) + h_(n-1)(t - 1). Nathanson displays 15 to 17,
BJS display 18. PROVED from integrableOn_shift_c8, contOn_fn_c8 and contOn_shift_c8 of
Prove1122bContinuous8.lean. -/
theorem fshift_integrable_tp306 (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : 3 ≤ s) :
    MeasureTheory.IntegrableOn (fun t : ℝ => bjsF306 m (t - 1)) (Set.Ioi s) := by
  have hdom : ∀ t, s < t → (Odd m ∧ 1 ≤ t - 1) ∨ (Even m ∧ 2 ≤ t - 1) := fun t ht => by
    rcases Nat.even_or_odd m with he | ho
    · exact Or.inr ⟨he, by linarith⟩
    · exact Or.inl ⟨ho, by linarith⟩
  have hf : ContinuousOn (bjsF306 m) (Set.Ici (s - 1)) := by
    rcases Nat.even_or_odd m with he | ho
    · exact ((contOn_fn_c8 m).2 he).mono (Set.Ici_subset_Ici.mpr (by linarith))
    · exact ((contOn_fn_c8 m).1 ho).mono (Set.Ici_subset_Ici.mpr (by linarith))
  exact integrableOn_shift_c8 m hm s (by linarith)
    ((contOn_shift_c8 _ s hf).mono Set.Ioi_subset_Ici_self) hdom

/-- The exact statement of leaf306_stieltjes_large_arith_tp, PROVED from the LEAF above,
the integrability, Lemma 9 at s0 = 3, display 16, display 18 and display 31: the four terms of display 34 are
bounded as in displays 35 to 38 and sum to at most τ_(n-1) ξ_3 times ε e ^ 2 h(s), and
τ_(n-1) ξ_3 ≤ τ_n because ξ_3 is in both maxima of display 31. -/
theorem leaf306_stieltjes_large_arith_tp_of_split (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K)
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
  have hH := leaf306_lemma10_kappa3_tp s hs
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

/-- Check, not a new statement: leaf306_stieltjes_large_arith_tp_of_split has the type of the
LEAF leaf306_stieltjes_large_arith_tp of Split306TwoParamC.lean. -/
example : (type_of% @leaf306_stieltjes_large_arith_tp) =
    (type_of% @leaf306_stieltjes_large_arith_tp_of_split) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.hSieve_shift_le_tp306
#print axioms LeanLab.Cai2002.display16_tp306
#print axioms LeanLab.Cai2002.leaf306_stieltjes_large_arith_tp_of_split
