import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_wellspaced1129

/-!
Split of `leaf_jutila_meansq1129`, the second step of display 3.6 of Jutila 1977, Math. Scand. 41,
page 52, "the last step by" Lemma-4.

Printed route. Lemma-4 of page 49, quoted from Graham, evaluates the Barban and Vehov form 2.4,
`S = ∑_{n ≤ x} (∑_{d ∣ n} λ_d)²`, with the weights 2.5 and 2.6. Display 3.6 needs the mean square
of the coefficients `a_n = a(n) e^(-n/X) n^(-α)` against `1 / b_n` over `z₁ < n ≤ x`. The steps:
* `1 / b_n ≤ 10 n` on the range, for `M ≤ z₁`, `N ≥ x` and `x ≥ 2 z₁`. PROVED, `jutB_lower1129`.
* Lemma-4, in the upper bound form `∑_{2 ≤ n ≤ m} a(n)² ≪ m (1/ℓ + 1/ℓ²)`, `ℓ = log (z₂ / z₁)`.
  This is the one open step, `leaf_jutila_graham_lemma4_upper1129`, CITED.
* The passage from Lemma-4 to the weighted sum `∑ a(n)² n^(1 - 2α)`, which Jutila leaves to the
  reader, done here by a dyadic sum in place of partial summation. PROVED, `jut_dyadic1129`.
The wiring `leaf_jutila_meansq1129_split` has the byte identical statement of the split leaf.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: Jutila 1977 page 49, Lemma-4, quoted from Graham, in upper bound form. Lemma-4 prints
`S = x / ℓ + O(x / ℓ²)` for `x ≥ z₂` and `S = x log (x / z₁) / ℓ² + O(x / ℓ²)` for `z₁ < x < z₂`,
with `ℓ = log (z₂ / z₁)` and `S` the form 2.4 with the weights 2.5 and 2.6. Since
`log (x / z₁) ≤ ℓ` for `x < z₂`, both cases give `S ≪ x (1/ℓ + 1/ℓ²)`. The term `n = 1`, which is
`a(1)² = 1`, is left out here: with it the printed formula cannot hold uniformly for `x` small
against `ℓ²`, see `jutila_lemma4_uniform_reading_false1129` below; for `m ≤ z₁` the sum is zero. Class HARD. CITED.
Graham page 84 is available at https://doi.org/10.1016/0022-314X(78)90010-0. -/
theorem leaf_jutila_graham_lemma4_upper1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : ℝ, 1 < z₁ → z₁ < z₂ → ∀ m : ℕ,
      ∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤
        C * m * (1 / Real.log (z₂ / z₁) + 1 / Real.log (z₂ / z₁) ^ 2) := by
  sorry

/-- A remark on the quoted form of Lemma-4, Jutila 1977 page 49, second case: read with one
absolute implied constant for all `1 < z₁ < x < z₂`, the estimate
`S = x log (x / z₁) / ℓ² + O(x / ℓ²)`, `ℓ = log (z₂ / z₁)`, with `S = ∑_{n ≤ x} a(n)²` as in
display 2.4, cannot hold: the term `n = 1` alone gives `S ≥ 1`, while for `z₁ = 3/2`, `x = 2`
and `z₂ → ∞` the right side tends to `0`. PROVED. This is why the open step above leaves out
the term `n = 1`. It does not touch Jutila's use of Lemma-4, where `x` is large. -/
theorem jutila_lemma4_uniform_reading_false1129 :
    ¬ ∃ C : ℝ, ∀ z₁ z₂ x : ℝ, 1 < z₁ → z₁ < x → x < z₂ →
      |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, jutA1129 z₁ z₂ n ^ 2 -
          x * Real.log (x / z₁) / Real.log (z₂ / z₁) ^ 2| ≤
        C * (x / Real.log (z₂ / z₁) ^ 2) := by
  rintro ⟨C, h⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = |C| + 3 := ⟨_, rfl⟩
  have hl3 : 3 ≤ l := by rw [hl]; linarith [abs_nonneg C]
  have hCl : C ≤ l := by rw [hl]; linarith [le_abs_self C]
  have hexp : l + 1 ≤ Real.exp l := Real.add_one_le_exp l
  have hz2 : (2 : ℝ) < 3 / 2 * Real.exp l := by nlinarith
  have hlog : Real.log (3 / 2 * Real.exp l / (3 / 2)) = l := by
    have e : (3 / 2 * Real.exp l / (3 / 2) : ℝ) = Real.exp l := by field_simp
    rw [e, Real.log_exp]
  have h1 := h (3 / 2) (3 / 2 * Real.exp l) 2 (by norm_num) (by norm_num) hz2
  have hfloor : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hlog, hfloor] at h1
  have ha1 : jutA1129 (3 / 2) (3 / 2 * Real.exp l) 1 = 1 := by
    have := jutA_small1129 (3 / 2) (3 / 2 * Real.exp l) (by norm_num) (by linarith) 1
      (by norm_num)
    simpa using this
  have hS : 1 ≤ ∑ n ∈ Finset.Icc 1 2, jutA1129 (3 / 2) (3 / 2 * Real.exp l) n ^ 2 := by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton, ha1]
    nlinarith [sq_nonneg (jutA1129 (3 / 2) (3 / 2 * Real.exp l) (1 + 1))]
  have hlg : Real.log (2 / (3 / 2)) ≤ 1 / 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / (3 / 2))
    norm_num at this ⊢
    linarith
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ,
      S = ∑ n ∈ Finset.Icc 1 2, jutA1129 (3 / 2) (3 / 2 * Real.exp l) n ^ 2 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.log (2 / (3 / 2)) := ⟨_, rfl⟩
  rw [← hSdef] at h1 hS
  rw [← hg] at h1 hlg
  have hl2 : 0 < l ^ 2 := by positivity
  have h2 := (abs_le.mp h1).2
  have h3 := mul_le_mul_of_nonneg_right h2 hl2.le
  have e1 : (S - 2 * g / l ^ 2) * l ^ 2 = S * l ^ 2 - 2 * g := by field_simp
  have e2 : C * (2 / l ^ 2) * l ^ 2 = 2 * C := by field_simp
  rw [e1, e2] at h3
  nlinarith

/-- Jutila 1977 page 52, display 3.3 with the ranges 3.4 and 3.5: for `M ≤ n ≤ N` and `2M ≤ N`
the weight `b_n = n⁻¹ (e^(-n/N) - e^(-n/M))` is at least `1 / (10 n)`. PROVED. -/
theorem jutB_lower1129 (M N : ℝ) (hM : 0 < M) (hMN : 2 * M ≤ N) (n : ℕ) (hnM : M ≤ n)
    (hnN : (n : ℝ) ≤ N) (hn : 1 ≤ n) : 1 / (10 * (n : ℝ)) ≤ jutB1129 M N n := by
  have hN : 0 < N := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.exp (-((n : ℝ) / N)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = Real.exp (-((n : ℝ) / M)) := ⟨_, rfl⟩
  have ht1 : Real.exp (-1) ≤ t := by
    rw [ht]
    exact Real.exp_le_exp.mpr (neg_le_neg ((div_le_one hN).mpr hnN))
  have hw1 : w ≤ Real.exp (-1) := by
    rw [hw]
    exact Real.exp_le_exp.mpr (neg_le_neg ((one_le_div hM).mpr hnM))
  have hw2 : w ≤ t ^ 2 := by
    have e : t ^ 2 = Real.exp (-(2 * (n : ℝ) / N)) := by
      rw [ht, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [e, hw]
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, div_le_div_iff₀ hN hM]
    nlinarith
  have he1 : Real.exp (-1) ≤ 2 / 5 := by
    rw [Real.exp_neg]
    have h : (Real.exp 1)⁻¹ ≤ (5 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
    norm_num at h
    linarith
  have he2 : 1 / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    have h : (3 : ℝ)⁻¹ ≤ (Real.exp 1)⁻¹ :=
      inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    norm_num at h
    linarith
  have key : 1 / 10 ≤ t - w := by
    by_cases h : 1 / 2 ≤ t
    · linarith
    · have h' : t < 1 / 2 := not_le.mp h
      have h3 : 1 / 3 ≤ t := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h'.le)]
  unfold jutB1129
  rw [← ht, ← hw, div_le_div_iff₀ (by positivity) hn0]
  have := mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ 10 * (n : ℝ))
  linarith

/-- One dyadic block of the passage from Lemma-4 to display 3.6: if `∑_{2 ≤ n ≤ m} a(n)² ≤ G m`
for all `m`, then for `k ≥ 1`, `m ≤ 2k` and `0 ≤ β ≤ 1`,
`∑_{k < n ≤ m} a(n)² n^(-β) ≤ 2 G m^(1 - β)`. PROVED. -/
theorem jut_block1129 (G z₁ z₂ β : ℝ) (hG0 : 0 ≤ G) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hG : ∀ m : ℕ, ∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤ G * m)
    (k m : ℕ) (hk : 1 ≤ k) (hm : m ≤ 2 * k) :
    ∑ n ∈ Finset.Ioc k m, jutA1129 z₁ z₂ n ^ 2 * (n : ℝ) ^ (-β) ≤
      2 * G * (m : ℝ) ^ (1 - β) := by
  by_cases hkm : m ≤ k
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    have := Real.rpow_nonneg (Nat.cast_nonneg m) (1 - β)
    positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2 : (2 : ℝ) ^ (-β) ≥ 1 / 2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : (-1 : ℝ) ≤ -β)
    rw [Real.rpow_neg_one] at this
    linarith
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-β) := Real.rpow_pos_of_pos (by norm_num) _
  have hmβ : (0 : ℝ) ≤ (m : ℝ) ^ (-β) := Real.rpow_nonneg hm0.le _
  have hterm : ∀ n ∈ Finset.Ioc k m, jutA1129 z₁ z₂ n ^ 2 * (n : ℝ) ^ (-β) ≤
      jutA1129 z₁ z₂ n ^ 2 * (2 * (m : ℝ) ^ (-β)) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hnm : (m : ℝ) / 2 ≤ n := by
      have : m ≤ 2 * n := by omega
      have : (m : ℝ) ≤ 2 * n := by exact_mod_cast this
      linarith
    have h1 : (n : ℝ) ^ (-β) ≤ ((m : ℝ) / 2) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnm (by linarith)
    have h3 : ((m : ℝ) / 2) ^ (-β) ≤ 2 * (m : ℝ) ^ (-β) := by
      rw [Real.div_rpow hm0.le (by norm_num), div_le_iff₀ h2pos]
      nlinarith
    exact mul_le_mul_of_nonneg_left (h1.trans h3) (sq_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsub : Finset.Ioc k m ⊆ Finset.Icc 2 m := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    rw [Finset.mem_Icc]
    omega
  have hS : ∑ n ∈ Finset.Ioc k m, jutA1129 z₁ z₂ n ^ 2 ≤ G * m :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => sq_nonneg _).trans (hG m)
  have e : (m : ℝ) ^ (1 - β) = (m : ℝ) * (m : ℝ) ^ (-β) := by
    rw [sub_eq_add_neg, Real.rpow_add hm0, Real.rpow_one]
  rw [e]
  have := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) ^ (-β))
  linarith

/-- The dyadic sum that replaces partial summation in the passage from Lemma-4 to display 3.6:
if `∑_{2 ≤ n ≤ m} a(n)² ≤ G m` for all `m`, then for `k ≥ 1`, `m ≤ 2^j k` and `0 ≤ β ≤ 1`,
`∑_{k < n ≤ m} a(n)² n^(-β) ≤ j · 2 G m^(1 - β)`. PROVED by induction on `j`. -/
theorem jut_dyadic1129 (G z₁ z₂ β : ℝ) (hG0 : 0 ≤ G) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hG : ∀ m : ℕ, ∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤ G * m) :
    ∀ j k m : ℕ, 1 ≤ k → m ≤ 2 ^ j * k →
      ∑ n ∈ Finset.Ioc k m, jutA1129 z₁ z₂ n ^ 2 * (n : ℝ) ^ (-β) ≤
        (j : ℝ) * (2 * G * (m : ℝ) ^ (1 - β)) := by
  intro j
  induction j with
  | zero =>
    intro k m _ hm
    rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    simp
  | succ j ih =>
    intro k m hk hm
    have hY : 0 ≤ 2 * G * (m : ℝ) ^ (1 - β) := by
      have := Real.rpow_nonneg (Nat.cast_nonneg m) (1 - β)
      positivity
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    by_cases h2 : m ≤ 2 * k
    · have h := jut_block1129 G z₁ z₂ β hG0 hβ0 hβ1 hG k m hk h2
      push_cast
      nlinarith
    · have hsplit : Finset.Ioc k m = Finset.Ioc k (2 * k) ∪ Finset.Ioc (2 * k) m :=
        (Finset.Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm
      rw [hsplit, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
      have h1 := jut_block1129 G z₁ z₂ β hG0 hβ0 hβ1 hG k (2 * k) hk le_rfl
      have h2' := ih (2 * k) m (by omega) (by rw [pow_succ, mul_assoc] at hm; exact hm)
      have hmono : ((2 * k : ℕ) : ℝ) ^ (1 - β) ≤ (m : ℝ) ^ (1 - β) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 2 * k ≤ m))
          (by linarith)
      have h3 := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 * G)
      push_cast at h1 h3 ⊢
      linarith

/-- One term of display 3.6: for `M ≤ n ≤ N`, `2M ≤ N` and `n ≥ 1`,
`|a_n|² / b_n ≤ 10 a(n)² n^(1 - 2α)`, with `a_n = a(n) e^(-n/X) n^(-α)`. PROVED from the lower
bound for `b_n` and `e^(-n/X) ≤ 1`. -/
theorem jut_meansq_term1129 (ε D α M N : ℝ) (hXpos : 0 < jutX1129 ε D) (hM : 0 < M)
    (h2MN : 2 * M ≤ N) (n : ℕ) (hn1' : 1 ≤ n) (hnM : M ≤ n) (hnN : (n : ℝ) ≤ N) :
    jutAco1129 ε D α n ^ 2 / jutB1129 M N n ≤
      10 * (jutA1129 (jutZ1_1129 ε D) (jutZ2_1129 ε D) n ^ 2 * (n : ℝ) ^ (-(2 * α - 1))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1'
  have hb := jutB_lower1129 M N hM h2MN n hnM hnN hn1'
  have hBpos : 0 < jutB1129 M N n := lt_of_lt_of_le (by positivity) hb
  have hb' : 1 ≤ jutB1129 M N n * (10 * (n : ℝ)) := by
    rwa [div_le_iff₀ (by positivity)] at hb
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = jutA1129 (jutZ1_1129 ε D) (jutZ2_1129 ε D) n := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp (-((n : ℝ) / jutX1129 ε D)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = jutB1129 M N n := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (n : ℝ) ^ (-α) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; exact (Real.exp_pos _).le
  have he1 : e ≤ 1 := by
    rw [he]
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ (n : ℝ) / jutX1129 ε D := div_nonneg hn0.le hXpos.le
    linarith
  have hAco : jutAco1129 ε D α n = a * e * P := by
    rw [ha, he, hP]; rfl
  have hpw : P ^ 2 * (n : ℝ) = (n : ℝ) ^ (-(2 * α - 1)) := by
    rw [hP, ← Real.rpow_natCast ((n : ℝ) ^ (-α)) 2, ← Real.rpow_mul hn0.le]
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]
    congr 1
    push_cast
    ring
  have hp0 : 0 ≤ (n : ℝ) ^ (-(2 * α - 1)) := Real.rpow_nonneg hn0.le _
  rw [← ha, ← hB, ← hpw, div_le_iff₀ (hB ▸ hBpos), hAco]
  rw [← hB] at hb'
  rw [← hpw] at hp0
  have he2 : e ^ 2 ≤ 1 := pow_le_one₀ he0 he1
  have hT0 : 0 ≤ 10 * (a ^ 2 * (P ^ 2 * (n : ℝ))) := by positivity
  have hA0 : 0 ≤ (a * e * P) ^ 2 := sq_nonneg _
  have hB0 : 0 ≤ B := by rw [hB]; exact hBpos.le
  have h1 : (a * e * P) ^ 2 ≤ (a * e * P) ^ 2 * (B * (10 * (n : ℝ))) :=
    le_mul_of_one_le_right hA0 hb'
  have h2 : 10 * (a ^ 2 * (P ^ 2 * (n : ℝ))) * e ^ 2 ≤ 10 * (a ^ 2 * (P ^ 2 * (n : ℝ))) :=
    mul_le_of_le_one_right hT0 he2
  have h4 := mul_le_mul_of_nonneg_right h2 hB0
  calc (a * e * P) ^ 2 ≤ (a * e * P) ^ 2 * (B * (10 * (n : ℝ))) := h1
    _ = 10 * (a ^ 2 * (P ^ 2 * (n : ℝ))) * e ^ 2 * B := by ring
    _ ≤ 10 * (a ^ 2 * (P ^ 2 * (n : ℝ))) * B := h4

/-- Jutila page 52, display 3.6, given the upper bound from Lemma 4 on page 49.
The dyadic argument exposes the Graham input as a premise. -/
theorem jutila_meansq_of_graham869
    (hGraham : type_of% leaf_jutila_graham_lemma4_upper1129) :
    type_of% leaf_jutila_meansq1129 := by
  intro ε hε hε1
  obtain ⟨C, hC, hgr⟩ := hGraham
  refine ⟨280 * C / ε, max (Real.exp (1 / ε)) 4, by positivity, ?_⟩
  intro D α M N hD hα hα1 hM hMz hxN
  have hD4 : 4 ≤ D := le_trans (le_max_right _ _) hD
  have hDe : Real.exp (1 / ε) ≤ D := le_trans (le_max_left _ _) hD
  have hDpos : 0 < D := by linarith
  have hD1 : 1 < D := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log D := ⟨_, rfl⟩
  have hL : 1 / ε ≤ L := by rw [hLdef]; exact (Real.le_log_iff_exp_le hDpos).mpr hDe
  have hεL : 1 ≤ ε * L := by
    rw [div_le_iff₀ hε] at hL
    linarith
  have hL1 : 1 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℝ, z₁ = jutZ1_1129 ε D := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : ℝ, z₂ = jutZ2_1129 ε D := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = jutX1129 ε D := ⟨_, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = jutx1129 ε D := ⟨_, rfl⟩
  have hz1 : 1 < z₁ := by rw [hz₁]; exact Real.one_lt_rpow hD1 (by linarith)
  have hz12 : z₁ < z₂ := by
    rw [hz₁, hz₂]; exact Real.rpow_lt_rpow_of_exponent_lt hD1 (by linarith)
  have hl : Real.log (z₂ / z₁) = ε * L := by
    rw [Real.log_div (by linarith) (by linarith), hz₁, hz₂, hLdef]
    unfold jutZ1_1129 jutZ2_1129
    rw [Real.log_rpow hDpos, Real.log_rpow hDpos]
    ring
  have hG : ∀ m : ℕ, ∑ n ∈ Finset.Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤ 2 * C / (ε * L) * m := by
    intro m
    refine (hgr z₁ z₂ hz1 hz12 m).trans ?_
    rw [hl]
    have hεL0 : 0 < ε * L := by linarith
    have h1 : 1 / (ε * L) ^ 2 ≤ 1 / (ε * L) := by
      rw [div_le_div_iff₀ (by positivity) hεL0]
      nlinarith
    have h2 : C * (m : ℝ) * (1 / (ε * L) + 1 / (ε * L) ^ 2) ≤
        C * (m : ℝ) * (2 * (1 / (ε * L))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc _ ≤ C * (m : ℝ) * (2 * (1 / (ε * L))) := h2
      _ = 2 * C / (ε * L) * m := by ring
  have hG0 : 0 ≤ 2 * C / (ε * L) := by positivity
  -- sizes of `X` and `x`
  have hX : X = Real.exp (L * (1 + 12 * ε)) := by
    rw [hXdef, hLdef]; unfold jutX1129; exact Real.rpow_def_of_pos hDpos _
  have hXpos : 0 < X := by rw [hX]; exact Real.exp_pos _
  have hx : x = X * L ^ 2 := by rw [hxdef, hXdef, hLdef]; rfl
  have hxpos : 0 < x := by rw [hx]; positivity
  have hXx : X ≤ x := by
    rw [hx]
    have : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    nlinarith
  have hz1X : 2 * z₁ ≤ X := by
    have hsq : (2 : ℝ) ≤ D ^ (1 / 2 : ℝ) := by
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      have := Real.rpow_le_rpow (by norm_num) hD4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    have hprod : D ^ (1 / 2 : ℝ) * z₁ = D ^ (1 + 7 * ε) := by
      rw [hz₁]; unfold jutZ1_1129
      rw [← Real.rpow_add hDpos]
      congr 1
      ring
    have hle : D ^ (1 + 7 * ε) ≤ X := by
      rw [hXdef]; unfold jutX1129
      exact Real.rpow_le_rpow_of_exponent_le hD1.le (by linarith)
    nlinarith
  have hxe : x ≤ Real.exp (4 * L) := by
    have h1 : X ≤ Real.exp (2 * L) := by
      rw [hX]; apply Real.exp_le_exp.mpr; nlinarith
    have h2 : L ^ 2 ≤ Real.exp (2 * L) := by
      have h3 : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
      have h4 : Real.exp (2 * L) = Real.exp L ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1
      rw [h4]
      exact pow_le_pow_left₀ hL0.le h3 2
    have h5 : Real.exp (4 * L) = Real.exp (2 * L) * Real.exp (2 * L) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hx, h5]
    exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  -- the floors
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊z₁⌋₊ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊x⌋₊ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈6 * L⌉₊ := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by
    rw [hk]; exact Nat.le_floor (by exact_mod_cast hz1.le)
  have hmx : (m : ℝ) ≤ x := by rw [hm]; exact Nat.floor_le hxpos.le
  have hJ1 : (6 : ℝ) * L ≤ J := by rw [hJ]; exact Nat.le_ceil _
  have hJ2 : (J : ℝ) ≤ 7 * L := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 6 * L)
    rw [← hJ] at this
    linarith
  have hmJ : m ≤ 2 ^ J * k := by
    have h1 : Real.exp (4 * L) ≤ (2 : ℝ) ^ J := by
      have e : (2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [e]
      apply Real.exp_le_exp.mpr
      have hlog2 := Real.log_two_gt_d9
      nlinarith
    have h2 : (m : ℝ) ≤ (2 : ℝ) ^ J * k := by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ J := by positivity
      nlinarith
    exact_mod_cast h2
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * α - 1 := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : β ≤ 1 := by linarith
  have hdy := jut_dyadic1129 (2 * C / (ε * L)) z₁ z₂ β hG0 hβ0 hβ1 hG J k m hk1 hmJ
  have hmpow : (m : ℝ) ^ (1 - β) ≤ x ^ (1 - β) :=
    Real.rpow_le_rpow (Nat.cast_nonneg m) hmx (by linarith)
  have hxp0 : 0 ≤ x ^ (1 - β) := Real.rpow_nonneg hxpos.le _
  have hU : ∑ n ∈ Finset.Ioc k m, jutA1129 z₁ z₂ n ^ 2 * (n : ℝ) ^ (-β) ≤
      28 * C / ε * x ^ (1 - β) := by
    refine hdy.trans ?_
    have h1 : (J : ℝ) * (2 * (2 * C / (ε * L)) * (m : ℝ) ^ (1 - β)) ≤
        7 * L * (2 * (2 * C / (ε * L)) * x ^ (1 - β)) :=
      mul_le_mul hJ2 (mul_le_mul_of_nonneg_left hmpow (by positivity))
        (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg m) _)) (by positivity)
    refine h1.trans (le_of_eq ?_)
    field_simp
    ring
  -- the terms
  have h2MN : 2 * M ≤ N := by
    rw [← hz₁] at hMz
    rw [← hxdef] at hxN
    linarith
  have hterm : ∀ n ∈ Finset.Ioc k m, jutAco1129 ε D α n ^ 2 / jutB1129 M N n ≤
      10 * (jutA1129 z₁ z₂ n ^ 2 * (n : ℝ) ^ (-β)) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hnz : z₁ ≤ n := by
      have h1 : z₁ < (k : ℝ) + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
      have h2 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hn1
      exact (h1.trans_le h2).le
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn2) hmx
    have h := jut_meansq_term1129 ε D α M N (hXdef ▸ hXpos) hM h2MN n (by omega)
      (le_trans (hz₁ ▸ hMz) hnz) (le_trans hnx (hxdef ▸ hxN))
    rw [← hz₁, ← hz₂, ← hβ] at h
    exact h
  have hidx : jutIdx1129 ε D = Finset.Ioc k m := by
    rw [hk, hm, hz₁, hxdef]; rfl
  rw [hidx, ← hxdef]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have h10 := mul_le_mul_of_nonneg_left hU (by norm_num : (0 : ℝ) ≤ 10)
  have hexp : (1 : ℝ) - β = 2 - 2 * α := by rw [hβ]; ring
  rw [hexp] at h10
  refine h10.trans (le_of_eq ?_)
  ring

/-- Jutila 1977 page 52, display 3.6, second step, assembled from the upper bound form of
Lemma-4, the lower bound for `b_n` and the dyadic sum. Statement byte identical to
`leaf_jutila_meansq1129`. No open step in this proof. -/
theorem leaf_jutila_meansq1129_split :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ C D₀ : ℝ, 0 ≤ C ∧ ∀ D α M N : ℝ, D₀ ≤ D → 1 / 2 ≤ α →
      α ≤ 1 → 0 < M → M ≤ jutZ1_1129 ε D → jutx1129 ε D ≤ N →
        ∑ n ∈ jutIdx1129 ε D, jutAco1129 ε D α n ^ 2 / jutB1129 M N n ≤
          C * jutx1129 ε D ^ (2 - 2 * α) :=
  jutila_meansq_of_graham869 leaf_jutila_graham_lemma4_upper1129

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_lemma4_uniform_reading_false1129
#print axioms LeanLab.LPZ2007.jutB_lower1129
#print axioms LeanLab.LPZ2007.jut_block1129
#print axioms LeanLab.LPZ2007.jut_dyadic1129
#print axioms LeanLab.LPZ2007.jut_meansq_term1129
#print axioms LeanLab.LPZ2007.jutila_meansq_of_graham869
#print axioms LeanLab.LPZ2007.leaf_jutila_meansq1129_split
