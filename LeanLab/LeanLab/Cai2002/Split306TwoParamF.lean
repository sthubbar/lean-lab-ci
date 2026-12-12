import LeanLab.Cai2002.Split306TwoParamE

/-
Split306TwoParamF: the HARD LEAF leaf306_stieltjes_large_tp of Split306TwoParamC.lean split,
ROUTE BURST S4 burst-20261208, KEEP GOING after units S4-01 and S4-02.
Bordignon, Johnston and Starichkova, arXiv 2207.09452v6, display 34, page 11, which is
Nathanson Theorem 9.5 applied to the function phi = f_(n-1) + B h. Here
* hSieve_antitone_tp306: h is nonincreasing on [0, ∞), PROVED;
* fn_antitone_tp306: f_m is nonincreasing on its domain, PROVED;
* leaf306_abel_stieltjes_tp: the Abel summation and Stieltjes comparison for ANY nonincreasing
  nonnegative phi on [2, ∞) with integrable shift, a LEAF of class HARD with no f_n and no h
  in it, only primes, g, V and display 29 at every upper end;
* leaf306_stieltjes_large_tp_final306: the exact statement of leaf306_stieltjes_large_tp,
  PROVED from them.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- h is nonincreasing on [0, ∞): constant e ^ (-2) up to 2, e ^ (-s) on (2, 3], 3 e ^ (-s) / s
beyond. PROVED. -/
theorem hSieve_antitone_tp306 (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    LeanLab.ChenExplicit.hSieve y ≤ LeanLab.ChenExplicit.hSieve x := by
  unfold LeanLab.ChenExplicit.hSieve
  by_cases hy2 : y ≤ 2
  · rw [if_pos hy2, if_pos (hxy.trans hy2)]
  · by_cases hy3 : y ≤ 3
    · rw [if_neg hy2, if_pos hy3]
      by_cases hx2 : x ≤ 2
      · rw [if_pos hx2]; exact exp_le_exp.mpr (by linarith)
      · rw [if_neg hx2, if_pos (hxy.trans hy3)]; exact exp_le_exp.mpr (by linarith)
    · rw [if_neg hy2, if_neg hy3]
      push Not at hy3
      have hy0 : 0 < y := by linarith
      have key : 3 * y⁻¹ * exp (-y) ≤ exp (-3) := by
        have h1 : 3 * y⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hy0]; linarith
        have h2 : exp (-y) ≤ exp (-3) := exp_le_exp.mpr (by linarith)
        calc 3 * y⁻¹ * exp (-y) ≤ 1 * exp (-3) :=
              mul_le_mul h1 h2 (exp_pos _).le (by norm_num)
          _ = exp (-3) := one_mul _
      by_cases hx2 : x ≤ 2
      · rw [if_pos hx2]; exact key.trans (exp_le_exp.mpr (by norm_num))
      · rw [if_neg hx2]
        by_cases hx3 : x ≤ 3
        · rw [if_pos hx3]; exact key.trans (exp_le_exp.mpr (by linarith))
        · rw [if_neg hx3]
          push Not at hx3
          have hx0 : 0 < x := by linarith
          have h1 : 3 * y⁻¹ ≤ 3 * x⁻¹ := by
            have := inv_anti₀ hx0 hxy
            linarith
          exact mul_le_mul h1 (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)

/-- Integrability of t ↦ f_m(t - 1) over t > a when 2 ≤ a for odd m, 3 ≤ a for even m. Helper. -/
theorem fshift_integrable_gen_tp306 (m : ℕ) (hm : 1 ≤ m) (a : ℝ)
    (ha : (Odd m ∧ 2 ≤ a) ∨ (Even m ∧ 3 ≤ a)) :
    MeasureTheory.IntegrableOn (fun t : ℝ => bjsF306 m (t - 1)) (Set.Ioi a) := by
  have hdom : ∀ t, a < t → (Odd m ∧ 1 ≤ t - 1) ∨ (Even m ∧ 2 ≤ t - 1) := fun t ht => by
    rcases ha with ⟨ho, h⟩ | ⟨he, h⟩
    · exact Or.inl ⟨ho, by linarith⟩
    · exact Or.inr ⟨he, by linarith⟩
  have hf : ContinuousOn (bjsF306 m) (Set.Ici (a - 1)) := by
    rcases ha with ⟨ho, h⟩ | ⟨he, h⟩
    · exact ((contOn_fn_c8 m).1 ho).mono (Set.Ici_subset_Ici.mpr (by linarith))
    · exact ((contOn_fn_c8 m).2 he).mono (Set.Ici_subset_Ici.mpr (by linarith))
  exact integrableOn_shift_c8 m hm a (by rcases ha with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith)
    ((contOn_shift_c8 _ a hf).mono Set.Ioi_subset_Ici_self) hdom

/-- f_m is nonincreasing on its domain, display 16: s f_m(s) is the integral of f_(m-1)(t - 1)
over t > s, nonincreasing since the integrand is nonnegative; for odd m and s ≤ 3 the integral
is over t > 3. f_1(s) = (3 - s) / s is nonincreasing. PROVED from leaf306_fn_nonneg and the
integrability helper above. -/
theorem fn_antitone_tp306 (m : ℕ) (hm : 1 ≤ m) (x y : ℝ)
    (hx : (Odd m ∧ 1 ≤ x) ∨ (Even m ∧ 2 ≤ x)) (hxy : x ≤ y) :
    bjsF306 m y ≤ bjsF306 m x := by
  have hx1 : 1 ≤ x := by rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rcases (show m = 1 ∨ ∃ k, m = k + 2 by
    rcases Nat.lt_or_ge m 2 with h | h
    · left; omega
    · right; exact ⟨m - 2, by omega⟩) with rfl | ⟨k, rfl⟩
  · simp only [bjsF306]
    by_cases hy3 : y ≤ 3
    · rw [if_pos hy3, if_pos (hxy.trans hy3)]
      have e : ∀ s : ℝ, 0 < s → (3 - s) / s = 3 / s - 1 := fun s hs => by field_simp
      rw [e y hy0, e x hx0]
      have : 3 / y ≤ 3 / x := div_le_div_of_nonneg_left (by norm_num) hx0 hxy
      linarith
    · rw [if_neg hy3]
      by_cases hx3 : x ≤ 3
      · rw [if_pos hx3]; exact div_nonneg (by linarith) hx0.le
      · rw [if_neg hx3]
  · -- m = k + 2: the numerator is the integral over t > a(s) of f_(k+1)(t - 1)
    have hpar : ∀ b : ℝ, ((Odd (k + 1) ∧ 2 ≤ b) ∨ (Even (k + 1) ∧ 3 ≤ b)) →
        ∀ c : ℝ, b ≤ c → 0 ≤ ∫ t in Set.Ioi c, bjsF306 (k + 1) (t - 1) := by
      intro b hb c hbc
      apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
      intro t ht
      simp only [Set.mem_Ioi] at ht
      apply leaf306_fn_nonneg
      rcases hb with ⟨ho, h⟩ | ⟨he, h⟩
      · exact Or.inl ⟨ho, by linarith⟩
      · exact Or.inr ⟨he, by linarith⟩
    have hmono : ∀ b : ℝ, ((Odd (k + 1) ∧ 2 ≤ b) ∨ (Even (k + 1) ∧ 3 ≤ b)) →
        ∀ c : ℝ, b ≤ c →
        ∫ t in Set.Ioi c, bjsF306 (k + 1) (t - 1) ≤ ∫ t in Set.Ioi b, bjsF306 (k + 1) (t - 1) := by
      intro b hb c hbc
      apply MeasureTheory.setIntegral_mono_set (fshift_integrable_gen_tp306 (k + 1) (by omega) b hb)
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        simp only [Set.mem_Ioi] at ht
        apply leaf306_fn_nonneg
        rcases hb with ⟨ho, h⟩ | ⟨he, h⟩
        · exact Or.inl ⟨ho, by linarith⟩
        · exact Or.inr ⟨he, by linarith⟩
      · exact (Set.Ioi_subset_Ioi hbc).eventuallyLE
    rcases Nat.even_or_odd (k + 2) with he | ho
    · have hne : ¬ Odd (k + 2) := Nat.not_odd_iff_even.mpr he
      have hk : Odd (k + 1) := by
        rcases he with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      have hx2 : 2 ≤ x := by rcases hx with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact absurd h hne; exact h]
      simp only [bjsF306, hne, false_and, if_false]
      have hb : (Odd (k + 1) ∧ 2 ≤ x) ∨ (Even (k + 1) ∧ 3 ≤ x) := Or.inl ⟨hk, hx2⟩
      exact div_le_div₀ (hpar x hb x le_rfl) (hmono x hb y hxy) hx0 hxy
    · have hk : Even (k + 1) := by
        rcases ho with ⟨r, hr⟩; exact ⟨r, by omega⟩
      simp only [bjsF306, ho, true_and]
      have hb3 : (Odd (k + 1) ∧ 2 ≤ (3 : ℝ)) ∨ (Even (k + 1) ∧ 3 ≤ (3 : ℝ)) :=
        Or.inr ⟨hk, le_rfl⟩
      by_cases hy3 : y ≤ 3
      · rw [if_pos hy3, if_pos (hxy.trans hy3)]
        exact div_le_div_of_nonneg_left (hpar 3 hb3 3 le_rfl) hx0 hxy
      · push Not at hy3
        rw [if_neg (not_le.mpr hy3)]
        have hby : (Odd (k + 1) ∧ 2 ≤ (3 : ℝ)) ∨ (Even (k + 1) ∧ 3 ≤ (3 : ℝ)) := hb3
        by_cases hx3 : x ≤ 3
        · rw [if_pos hx3]
          exact div_le_div₀ (hpar 3 hb3 3 le_rfl) (hmono 3 hb3 y hy3.le) hx0 hxy
        · push Not at hx3
          rw [if_neg (not_le.mpr hx3)]
          have hbx : (Odd (k + 1) ∧ 2 ≤ x) ∨ (Even (k + 1) ∧ 3 ≤ x) := Or.inr ⟨hk, hx3.le⟩
          exact div_le_div₀ (hpar x hbx x le_rfl) (hmono x hbx y hxy) hx0 hxy

/-- LEAF: Abel summation and the Stieltjes comparison of Nathanson Theorem 9.5, BJS display 34,
page 11, for any nonincreasing nonnegative phi on [2, ∞). With display 29 at every upper end
w ≤ z, the prime sum of g(p) V(p) phi(s_p), s_p = log (D / p) / log p, is at most
V(z) ((K - 1) phi(s - 1) + (K / s) times the integral of phi(t - 1) over t > s), s = log D / log z.
No f_n and no h occur. Float check: 9000 random cases, random g, minimal K from display 29,
random nonincreasing ramps, 0 violations. Class HARD: Abel summation over the primes of P
against V and a Riemann-Stieltjes comparison. -/
theorem leaf306_abel_stieltjes_tp (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (φ : ℝ → ℝ) (hφa : ∀ x y : ℝ, 2 ≤ x → x ≤ y → φ y ≤ φ x) (hφ0 : ∀ x : ℝ, 2 ≤ x → 0 ≤ φ x)
    (D : ℝ) (hD0 : 0 < D) (hs : 3 ≤ log D / log z)
    (hint : MeasureTheory.IntegrableOn (fun t : ℝ => φ (t - 1)) (Set.Ioi (log D / log z))) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        φ (log (D / (p : ℝ)) / log (p : ℝ)) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * φ (log D / log z - 1) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z), φ (t - 1)) := by
  sorry

/-- The exact statement of leaf306_stieltjes_large_tp, PROVED from the three pieces above with
phi = f_(n-1) + B h. -/
theorem leaf306_stieltjes_large_tp_final306 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ)
    (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (n : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 0 ≤ B) (D : ℝ) (hD0 : 0 < D)
    (hs : 3 ≤ log D / log z) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          B * LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * (bjsF306 (n - 1) (log D / log z - 1) +
            B * LeanLab.ChenExplicit.hSieve (log D / log z - 1)) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z),
            (bjsF306 (n - 1) (t - 1) + B * LeanLab.ChenExplicit.hSieve (t - 1))) := by
  have hdom : ∀ x : ℝ, 2 ≤ x → (Odd (n - 1) ∧ 1 ≤ x) ∨ (Even (n - 1) ∧ 2 ≤ x) := fun x hx => by
    rcases Nat.even_or_odd (n - 1) with he | ho
    · exact Or.inr ⟨he, hx⟩
    · exact Or.inl ⟨ho, by linarith⟩
  have hint_f := fshift_integrable_tp306 (n - 1) (by omega) (log D / log z) hs
  have hint_h := leaf306_hshift_integrable (log D / log z) (by linarith)
  exact leaf306_abel_stieltjes_tp P hP z hz g hgp K hK1 h29
    (fun x => bjsF306 (n - 1) x + B * LeanLab.ChenExplicit.hSieve x)
    (fun x y hx hxy => add_le_add (fn_antitone_tp306 (n - 1) (by omega) x y (hdom x hx) hxy)
      (mul_le_mul_of_nonneg_left (hSieve_antitone_tp306 x y (by linarith) hxy) hB))
    (fun x hx => add_nonneg (leaf306_fn_nonneg (n - 1) x (hdom x hx))
      (mul_nonneg hB (hSieve_nonneg306 x (by linarith))))
    D hD0 hs (hint_f.add (hint_h.const_mul B))

/-- Check, not a new statement: same type as the HARD LEAF of Split306TwoParamC.lean. -/
example : (type_of% @leaf306_stieltjes_large_tp) = (type_of% @leaf306_stieltjes_large_tp_final306) :=
  rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.hSieve_antitone_tp306
#print axioms LeanLab.Cai2002.leaf306_stieltjes_large_tp_final306
