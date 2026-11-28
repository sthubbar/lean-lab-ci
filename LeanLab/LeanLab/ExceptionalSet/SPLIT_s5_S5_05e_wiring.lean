import LeanLab.ExceptionalSet.SPLIT_s5_S5_05_display5inner
import LeanLab.ExceptionalSet.SPLIT_s5_S5_06_display7factor

/-!
# Wiring of the Karacuba display (8) chain, burst-20261127 S5-05e

Glue only. The assembly proofs `leaf_karW_display5_of_leaves`,
`leaf_karW_display7_of_leaves` and `leaf_karW_display8_split_feed1122` are copied verbatim, with
the open leaves `leaf_karW_display5_inner`, `leaf_karW_display7_factor`, `leaf_karW_display5`
and `leaf_karW_display7` replaced by their proved twins:

* `leaf_karW_display5_inner_of_leaves` in `SPLIT_s5_S5_05_display5inner`,
* `leaf_karW_display7_factor_of_leaves` in `SPLIT_s5_S5_06_display7factor`.

Results, each with a `type_of%` twin against the original statement:

* `leaf_karW_display5_wired`: the statement of `leaf_karW_display5`,
* `leaf_karW_display7_wired`: the statement of `leaf_karW_display7`,
* `leaf_karW_display8_split_feed1122_wired`: the statement of
  `leaf_karW_display8_split_feed1122`, conditional on the cited inputs `KarLemma1`,
  `KarLemma3`, `KarLemma4` taken as hypotheses, as in the original statement.

Source: A. A. Karacuba, display (5) to display (8), pp. 246 to 247.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- The exact statement of `leaf_karW_display5`, sorry free, wired through `leaf_karW_display5_inner_of_leaves`. -/
theorem leaf_karW_display5_wired (n k M : ℕ) (hk : 1 ≤ k) (c : ℝ) (B : ℕ → ℝ) :
    ‖∑ y ∈ Finset.range (M + 1), ∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖ ^ (4 * k ^ 2)
      ≤ ((M : ℝ) + 1) ^ (8 * k ^ 2 - 4 * k) *
        (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
          ‖∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)) ^ 2 *
        ∏ s ∈ Finset.Icc 1 n, ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
          ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
            eC (B s * (t : ℝ) * (μ : ℝ))‖ := by
  set a : ℕ → ℝ := fun y => ‖∑ z ∈ Finset.range (M + 1),
      eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖ with ha
  set R : ℝ := (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
          ‖∑ y ∈ Finset.range (M + 1), eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k)) ^ 2 *
        ∏ s ∈ Finset.Icc 1 n, ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
          ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
            eC (B s * (t : ℝ) * (μ : ℝ))‖ with hR
  have hinner : (∑ y ∈ Finset.range (M + 1), a y ^ (2 * k)) ^ (2 * k)
      ≤ ((M : ℝ) + 1) ^ (4 * k ^ 2 - 2 * k) * R := by
    have := leaf_karW_display5_inner_of_leaves n k M hk c B
    simpa only [ha, hR, mul_assoc] using this
  have hW : ‖∑ y ∈ Finset.range (M + 1), ∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖
      ≤ ∑ y ∈ Finset.range (M + 1), a y := norm_sum_le _ _
  have hm1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [M.cast_nonneg (α := ℝ)]
  have hW2 : ‖∑ y ∈ Finset.range (M + 1), ∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖ ^ (2 * k)
      ≤ ((M : ℝ) + 1) ^ (2 * k - 1) * ∑ y ∈ Finset.range (M + 1), a y ^ (2 * k) :=
    (pow_le_pow_left₀ (norm_nonneg _) hW _).trans
      (karW_holder_y M k hk a (fun y => norm_nonneg _))
  have he : 4 * k ^ 2 = 2 * k * (2 * k) := by ring
  rw [he, pow_mul]
  have hS0 : 0 ≤ ∑ y ∈ Finset.range (M + 1), a y ^ (2 * k) :=
    Finset.sum_nonneg (fun y _ => pow_nonneg (norm_nonneg _) _)
  calc (‖∑ y ∈ Finset.range (M + 1), ∑ z ∈ Finset.range (M + 1),
        eC (c + ∑ j ∈ Finset.Icc 1 n, B j * (((y * z : ℕ) : ℝ) ^ j))‖ ^ (2 * k)) ^ (2 * k)
      ≤ (((M : ℝ) + 1) ^ (2 * k - 1) * ∑ y ∈ Finset.range (M + 1), a y ^ (2 * k)) ^ (2 * k) :=
        pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hW2 _
    _ = ((M : ℝ) + 1) ^ ((2 * k - 1) * (2 * k)) *
          (∑ y ∈ Finset.range (M + 1), a y ^ (2 * k)) ^ (2 * k) := by
        rw [mul_pow, ← pow_mul]
    _ ≤ ((M : ℝ) + 1) ^ ((2 * k - 1) * (2 * k)) * (((M : ℝ) + 1) ^ (4 * k ^ 2 - 2 * k) * R) := by
        gcongr
    _ = ((M : ℝ) + 1) ^ (8 * k ^ 2 - 4 * k) * R := by
        rw [← mul_assoc, ← pow_add]
        congr 2
        have h1 : 2 * k - 1 + 1 = 2 * k := by omega
        zify [show 1 ≤ 2 * k by omega, show 2 * k ≤ 4 * k ^ 2 by nlinarith,
          show 4 * k ≤ 8 * k ^ 2 by nlinarith]
        ring
    _ = _ := by rw [hR]; ring

example : type_of% @leaf_karW_display5 := leaf_karW_display5_wired

/-- The exact statement of `leaf_karW_display7`, sorry free, wired through `leaf_karW_display7_factor_of_leaves`. -/
theorem leaf_karW_display7_wired (h3 : KarLemma3) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ cc0 : ℝ, 0 < cc0 ∧
        ∀ (N P n : ℕ) (f : ℝ → ℝ) (T : Finset ℕ) (a k : ℕ), 0 < P → 2 ≤ n →
          karN0 c1 c2 c4 ≤ n → Real.exp (cc0 * (n : ℝ) ^ 2) ≤ P →
          KarHyp c0 c1 c2 c3 N P n f T → N ≤ a → a + karP2 c1 n P ^ 2 ≤ N + P →
          n * (n + 1) ≤ 4 * k →
          ∏ s ∈ Finset.Icc 1 n,
              ∑ μ ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖
            ≤ 2 ^ (8 * k ^ 2) * (30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
              (Real.log (P : ℝ)) ^ n * ((karP2 c1 n P : ℝ) + 1) ^ (n * (n + 1)) *
              (P : ℝ) ^ (-(min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ)))) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  obtain ⟨cc1, hcc1, H⟩ :=
    leaf_karW_display7_factor_of_leaves h3 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  refine ⟨max cc1 1, by positivity, ?_⟩
  intro N P n f T a k hP hn hn0 hbig hH ha haP hnk
  have hbig1 : Real.exp (cc1 * (n : ℝ) ^ 2) ≤ P :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      hbig
  have hlogP : (n : ℝ) ^ 2 ≤ Real.log P := by
    have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
    rw [Real.le_log_iff_exp_le hP0]
    refine le_trans (Real.exp_le_exp.2 ?_) hbig
    have : (1 : ℝ) ≤ max cc1 1 := le_max_right _ _
    nlinarith [sq_nonneg (n : ℝ)]
  have hT : T ⊆ Finset.Icc 2 n := hH.2.2.1
  set M : ℕ := karP2 c1 n P with hM
  set ρ : ℝ := min (c1 / 3) (min c3 c4) with hρ
  set A : ℝ := 2 ^ (8 * k) * (30 * (k : ℝ) ^ 2) * (9 * (n : ℝ)) * Real.log (P : ℝ) with hA
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : 1 ≤ k := by nlinarith
  have hA1 : 9 * (k : ℝ) ^ 2 ≤ A := by
    have h2 : (1 : ℝ) ≤ 2 ^ (8 * k) := one_le_pow₀ (by norm_num)
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hL : 1 ≤ 9 * (n : ℝ) * Real.log P := by nlinarith
    have : 30 * (k : ℝ) ^ 2 ≤ A := by
      rw [hA]
      have h0 : 0 ≤ 30 * (k : ℝ) ^ 2 := by positivity
      calc 30 * (k : ℝ) ^ 2 = 1 * (30 * (k : ℝ) ^ 2) * 1 := by ring
        _ ≤ 2 ^ (8 * k) * (30 * (k : ℝ) ^ 2) * (9 * (n : ℝ) * Real.log P) := by gcongr
        _ = _ := by ring
    nlinarith [sq_nonneg (k : ℝ)]
  set g : ℕ → ℝ := fun s => A * ((M : ℝ) + 1) ^ (2 * s) *
    (if s ∈ T then (P : ℝ) ^ (-(ρ * (s : ℝ))) else 1) with hg
  have hfac : ∀ s ∈ Finset.Icc 1 n,
      0 ≤ ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖ :=
    fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hle : ∀ s ∈ Finset.Icc 1 n,
      ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖
        ≤ g s := by
    intro s hs
    by_cases hsT : s ∈ T
    · have := H N P n f T a k hP hn hn0 hbig1 hH ha haP hnk s hsT
      simp only [hg, if_pos hsT]
      rw [hA]; simpa [hM, hρ, mul_assoc] using this
    · simp only [hg, if_neg hsT, mul_one]
      refine (karW_frak_trivial _ _).trans ?_
      have hb : ((2 * (k * M ^ s) + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) * ((M : ℝ) + 1) ^ s := by
        push_cast
        have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hMs : (M : ℝ) ^ s ≤ ((M : ℝ) + 1) ^ s := pow_le_pow_left₀ (by positivity) (by linarith) s
        have hMs1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ s := one_le_pow₀ (by linarith [M.cast_nonneg (α := ℝ)])
        nlinarith
      calc ((2 * (k * M ^ s) + 1 : ℕ) : ℝ) ^ 2 ≤ (3 * (k : ℝ) * ((M : ℝ) + 1) ^ s) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hb 2
        _ = 9 * (k : ℝ) ^ 2 * ((M : ℝ) + 1) ^ (2 * s) := by ring
        _ ≤ A * ((M : ℝ) + 1) ^ (2 * s) := by gcongr
  have hprod := Finset.prod_le_prod₀ hfac hle
  refine hprod.trans ?_
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hTI : Finset.Icc 1 n ∩ T = T := by
    apply Finset.inter_eq_right.2
    intro x hx
    have := hT hx
    simp only [Finset.mem_Icc] at this ⊢
    omega
  have hite : ∏ s ∈ Finset.Icc 1 n, (if s ∈ T then (P : ℝ) ^ (-(ρ * (s : ℝ))) else 1)
      = (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ)))) := by
    rw [Finset.prod_ite_mem, hTI, ← Real.rpow_sum_of_pos hP0, Finset.mul_sum,
      Finset.sum_neg_distrib]
  have hpowsum : ∏ s ∈ Finset.Icc 1 n, ((M : ℝ) + 1) ^ (2 * s) = ((M : ℝ) + 1) ^ (n * (n + 1)) := by
    rw [Finset.prod_pow_eq_pow_sum, karW_sum_two_s]
  have hprodg : ∏ s ∈ Finset.Icc 1 n, g s
      = A ^ n * ((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ)))) := by
    simp only [hg]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hite, hpowsum, Finset.prod_const,
      Nat.card_Icc, Nat.add_sub_cancel]
  rw [hprodg]
  have hnk' : n ≤ k := by nlinarith
  have h2 : ((2 : ℝ) ^ (8 * k)) ^ n ≤ 2 ^ (8 * k ^ 2) := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith
  have hAn : A ^ n = ((2 : ℝ) ^ (8 * k)) ^ n * ((30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
      (Real.log (P : ℝ)) ^ n) := by
    rw [hA]; simp only [mul_pow]; ring
  have hlog0 : 0 ≤ Real.log (P : ℝ) := le_trans (by positivity) hlogP
  have hR0 : 0 ≤ (30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n * (Real.log (P : ℝ)) ^ n := by
    positivity
  have hQ0 : 0 ≤ ((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ)))) := by
    have := Real.rpow_nonneg hP0.le (-(ρ * (∑ s ∈ T, (s : ℝ))))
    positivity
  calc A ^ n * ((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ))))
      = ((2 : ℝ) ^ (8 * k)) ^ n * ((30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
          (Real.log (P : ℝ)) ^ n) *
          (((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ))))) := by
        rw [hAn]; ring
    _ ≤ 2 ^ (8 * k ^ 2) * ((30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
          (Real.log (P : ℝ)) ^ n) *
          (((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ))))) := by
        gcongr
    _ = _ := by ring

example : type_of% @leaf_karW_display7 := leaf_karW_display7_wired

/-- The exact statement of `leaf_karW_display8_split_feed1122`, with its two open leaves wired to their proved twins. Conditional on `KarLemma1`, `KarLemma3`, `KarLemma4` as hypotheses. -/
theorem leaf_karW_display8_split_feed1122_wired (h1 : KarLemma1) (h3 : KarLemma3) (h4 : KarLemma4) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ C0 cc0 : ℝ, 0 < C0 ∧ 0 < cc0 ∧
        ∀ (N P n : ℕ) (f : ℝ → ℝ) (T : Finset ℕ) (a l : ℕ), 0 < P → 2 ≤ n →
          karN0 c1 c2 c4 ≤ n → Real.exp (cc0 * (n : ℝ) ^ 2) ≤ P →
          KarHyp c0 c1 c2 c3 N P n f T → N ≤ a → a + karP2 c1 n P ^ 2 ≤ N + P → 1 ≤ l →
          ((n * (n + 1) : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ l
            ≤ min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ)) →
          min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ))
            < ((n * (n + 1) : ℕ) : ℝ) * (1 - 1 / (n : ℝ)) ^ (l - 1) →
          ‖∑ y ∈ Finset.range (karP2 c1 n P + 1), ∑ z ∈ Finset.range (karP2 c1 n P + 1),
            eC (f (a : ℝ) + ∑ j ∈ Finset.Icc 1 n,
              iteratedDeriv j f (a : ℝ) / (j.factorial : ℝ) * (((y * z : ℕ) : ℝ) ^ j))‖
          ≤ C0 *
            ((30 * (((n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ : ℕ) : ℝ)) ^ 2) ^ n *
              (9 * (n : ℝ)) ^ n * (20 * (n : ℝ)) ^ (n * (n + 1) * l) *
              (Real.log (P : ℝ)) ^ n) ^
              (1 / (4 * (((n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ : ℕ) : ℝ)) ^ 2)) *
            ((karP2 c1 n P : ℝ) + 1) ^ 2 *
            (P : ℝ) ^ (-(min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ)) /
              (8 * (((n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ : ℕ) : ℝ)) ^ 2))) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  obtain ⟨cc0, hcc0, h7⟩ := leaf_karW_display7_wired h3 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  refine ⟨16, cc0, by norm_num, hcc0, ?_⟩
  intro N P n f T a l hP hn hn0 hbig hH ha haP hl hlo _hhi
  have hn12r : (12 : ℝ) ≤ n := le_trans (le_max_left _ _) hn0
  have hn12 : 12 ≤ n := by exact_mod_cast hn12r
  set k : ℕ := n * l + ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ with hk
  have hfl : n * (n + 1) ≤ 4 * ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ := by
    have h : ((n * (n + 1) : ℕ) : ℝ) / 4 + 1 < (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    generalize ⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊ = F at h ⊢
    have h' : ((n * (n + 1) : ℕ) : ℝ) ≤ ((4 * F : ℕ) : ℝ) := by
      rw [Nat.cast_mul 4 F]; push_cast at h ⊢; linarith
    exact_mod_cast h'
  have hnk : n * (n + 1) ≤ 4 * k := by rw [hk]; nlinarith
  have hk1 : 1 ≤ k := by nlinarith
  have hP1 : (1 : ℝ) < P := by
    refine lt_of_lt_of_le ?_ hbig
    rw [← Real.exp_zero]; apply Real.exp_lt_exp.2
    have : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    positivity
  have hA := leaf_karW_display5_wired n k (karP2 c1 n P) hk1 (f (a : ℝ))
    (fun j => iteratedDeriv j f (a : ℝ) / (j.factorial : ℝ))
  have hB := leaf_karW_lemma1_J h1 n l k (karP2 c1 n P) hn12 hl hk
  have hC := h7 N P n f T a k hP hn hn0 hbig hH ha haP hnk
  have hJ0 : 0 ≤ ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
      ‖∑ y ∈ Finset.range (karP2 c1 n P + 1),
        eC (∑ j : Fin n, α j * (y : ℝ) ^ ((j : ℕ) + 1))‖ ^ (2 * k) :=
    MeasureTheory.setIntegral_nonneg (MeasurableSet.univ_pi (fun _ => measurableSet_Icc))
      (fun _ _ => by positivity)
  have hcomb := karW_display8_combine n l k (karP2 c1 n P) (P : ℝ)
    (min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ))) _ _ _ hk1 hnk (by omega) hP1
    (karW_P2_le_sqrt hc11 n P hP1.le) (norm_nonneg _) hJ0
    (Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))) hA hB hC hlo
  simpa using hcomb

example : type_of% @leaf_karW_display8_split_feed1122 := leaf_karW_display8_split_feed1122_wired

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
