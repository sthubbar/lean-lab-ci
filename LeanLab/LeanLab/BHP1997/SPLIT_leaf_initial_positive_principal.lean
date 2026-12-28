/-
Split of `leaf_initial_positive_principal` in
`LeanLab.BHP1997.SPLIT_leaf_upper_initial_mean_value`.
The positive-height integral for a principal character is separated into
four sample bounds: the lower and upper height bands, each on the two halves
of the dyadic index window. Each leaf is a single well-spaced sum bound, and
the assembly discretizes the integral by two well-spaced sets, splits each
set at the height threshold and splits the dyadic sum at the middle index,
with no remaining open step.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_upper_initial_mean_value

namespace LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

open Classical Filter MeasureTheory DecompC165b Decomp312c Decomp132
open Task308 MinorantDefs1208
open scoped BigOperators

set_option quotPrecheck false

set_option quotPrecheck false in local notation "bump" =>
  (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ))

/-- Page 32, display 4.24: the tapered initial rough coefficient is in
the unit interval, so its individual Dirichlet summand has norm at most
the reciprocal square root of its positive index. -/
lemma initial_summand_norm_le_t12929 (x t : ℝ) {q k : ℕ}
    (χ : DirichletCharacter ℂ q) (hk : 0 < k) :
    ‖((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
      (k : ℂ) ^ Thm4.half t‖ ≤ 1 / Real.sqrt (k : ℝ) := by
  have hc0 : 0 ≤ lowerC1 x k := (roughIndicator_mem k (lowCut x)).1
  have hc1 : lowerC1 x k ≤ 1 := (roughIndicator_mem k (lowCut x)).2
  have hb0 : 0 ≤ bump ((k : ℝ) / x) := ContDiffBump.nonneg _
  have hb1 : bump ((k : ℝ) / x) ≤ 1 := ContDiffBump.le_one _
  have ha0 : 0 ≤ bump ((k : ℝ) / x) * lowerC1 x k := mul_nonneg hb0 hc0
  have ha1 : bump ((k : ℝ) / x) * lowerC1 x k ≤ 1 := by
    calc
      _ ≤ 1 * lowerC1 x k := mul_le_mul_of_nonneg_right hb1 hc0
      _ ≤ 1 := by simpa only [one_mul] using hc1
  have hchar : (bump ((k : ℝ) / x) * lowerC1 x k) * ‖χ (k : ZMod q)‖ ≤ 1 := by
    calc
      _ ≤ 1 * ‖χ (k : ZMod q)‖ :=
        mul_le_mul_of_nonneg_right ha1 (norm_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using χ.norm_le_one (k : ZMod q)
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha0, Complex.norm_natCast_cpow_of_pos hk]
  have hh : (Thm4.half t).re = (1 / 2 : ℝ) := by simp [Thm4.half]
  rw [hh, ← Real.sqrt_eq_rpow]
  exact div_le_div_of_nonneg_right hchar (Real.sqrt_nonneg _)

/-- Page 32, display 4.24: taking absolute values gives the number of
samples times the sum of reciprocal square roots on the index window.
This bound does not assert a logarithmic saving. -/
lemma initial_sample_absolute_bound_t12929 (x : ℝ) (a b : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (S : Finset ℝ) :
    (∑ t ∈ S,
      ‖∑ k ∈ Finset.Ioc a b,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖) ≤
      (S.card : ℝ) * ∑ k ∈ Finset.Ioc a b, 1 / Real.sqrt (k : ℝ) := by
  calc
    _ ≤ ∑ t ∈ S, ∑ k ∈ Finset.Ioc a b,
        ‖((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖ :=
      Finset.sum_le_sum fun t _ => norm_sum_le _ _
    _ ≤ ∑ _t ∈ S, ∑ k ∈ Finset.Ioc a b, 1 / Real.sqrt (k : ℝ) := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro k hk
      exact initial_summand_norm_le_t12929 x t χ
        (lt_of_le_of_lt (Nat.zero_le a) (Finset.mem_Ioc.mp hk).1)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- Page 32, display 4.24: if the modulus is below the roughness cutoff,
the principal character is one on every nonzero rough coefficient. -/
lemma initial_principal_coefficient_t12929 (x : ℝ) {q k : ℕ}
    (hq : 1 ≤ q) (hcut : q < lowCut x) :
    ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ q) (k : ZMod q) =
      ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) := by
  by_cases hk : k = 1 ∨ lowCut x ≤ k.minFac
  · have hcop : k.Coprime q := by
      rcases hk with hk | hk
      · subst k
        exact Nat.coprime_one_left q
      · exact Nat.coprime_of_lt_minFac (by omega) (hcut.trans_le hk)
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime k q).mpr hcop), mul_one]
  · have hc : lowerC1 x k = 0 := by simp [lowerC1, roughIndicator, hk]
    simp [hc]

/-- Page 32, display 4.24: every fixed logarithmic modulus bound is
eventually smaller than the cutoff x to the power 11/90. -/
lemma initial_log_modulus_below_cut_t12929 (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ,
      (q : ℝ) ≤ Real.log x ^ A → q < lowCut x := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop A
    (show (0 : ℝ) < 11 / 90 by norm_num)).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hsmall, eventually_gt_atTop (1 : ℝ)] with x hx hx1 q hq
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hp0 : 0 < x ^ (11 / 90 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hp : Real.log x ^ A ≤ (1 / 2 : ℝ) * x ^ (11 / 90 : ℝ) := by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hlog0 A), abs_of_nonneg hp0.le] using hx
  have hceil : x ^ (11 / 90 : ℝ) ≤ (lowCut x : ℝ) := by
    exact Nat.le_ceil _
  have hlt : (q : ℝ) < (lowCut x : ℝ) := by linarith
  exact_mod_cast hlt

/-- Page 32, display 4.24: below the roughness cutoff the entire
principal-character sample sum agrees with the untwisted sample sum. -/
lemma initial_principal_sample_eq_t12929 (x : ℝ) (a b : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q) (hcut : q < lowCut x)
    (hχ : χ = 1) (S : Finset ℝ) :
    (∑ t ∈ S,
      ‖∑ k ∈ Finset.Ioc a b,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖) =
    ∑ t ∈ S,
      ‖∑ k ∈ Finset.Ioc a b,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) /
          (k : ℂ) ^ Thm4.half t‖ := by
  subst χ
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [initial_principal_coefficient_t12929 x hq hcut]

/-- LEAF: Step 1 of 4, the lower height band for the lower half of the dyadic
index window. For principal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `exp((log x)^(1/3))`
and `x^(1/4)` of the norm of the tapered rough sum over `(x/2, x]` at positive
height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. -/
theorem leaf_initial_positive_principal_low_first
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (1 / 4 : ℝ)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Xq, hXq⟩ := eventually_atTop.mp (initial_log_modulus_below_cut_t12929 A)
  suffices hunt : ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ S : Finset ℝ,
      (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
        t ≤ x ^ (1 / 4 : ℝ)) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
      (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) /
          (k : ℂ) ^ Thm4.half t‖) ≤
        C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) by
    obtain ⟨C, X, hbound⟩ := hunt
    refine ⟨C, max X Xq, ?_⟩
    intro x hx q hq hqA χ hχ S hS hsep
    rw [initial_principal_sample_eq_t12929 x _ _ χ hq
      (hXq x ((le_max_right _ _).trans hx) q hqA) hχ S]
    exact hbound x ((le_max_left _ _).trans hx) S hS hsep
  sorry

/-- LEAF: Step 2 of 4, the lower height band for the upper half of the dyadic
index window. For principal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `exp((log x)^(1/3))`
and `x^(1/4)` of the norm of the tapered rough sum over `(x, 2x]` at positive
height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. -/
theorem leaf_initial_positive_principal_low_second
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (1 / 4 : ℝ)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Xq, hXq⟩ := eventually_atTop.mp (initial_log_modulus_below_cut_t12929 A)
  suffices hunt : ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ S : Finset ℝ,
      (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
        t ≤ x ^ (1 / 4 : ℝ)) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
      (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) /
          (k : ℂ) ^ Thm4.half t‖) ≤
        C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) by
    obtain ⟨C, X, hbound⟩ := hunt
    refine ⟨C, max X Xq, ?_⟩
    intro x hx q hq hqA χ hχ S hS hsep
    rw [initial_principal_sample_eq_t12929 x _ _ χ hq
      (hXq x ((le_max_right _ _).trans hx) q hqA) hχ S]
    exact hbound x ((le_max_left _ _).trans hx) S hS hsep
  sorry

/-- LEAF: Step 3 of 4, the upper height band for the lower half of the dyadic
index window. For principal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `x^(1/4)` and
`x^(0.45 - 2 * ε / 3)` of the norm of the tapered rough sum over `(x/2, x]`
at positive height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. -/
theorem leaf_initial_positive_principal_high_first
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Xq, hXq⟩ := eventually_atTop.mp (initial_log_modulus_below_cut_t12929 A)
  suffices hunt : ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ S : Finset ℝ,
      (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
        t ≤ x ^ (0.45 - 2 * ε / 3)) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
      (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) /
          (k : ℂ) ^ Thm4.half t‖) ≤
        C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) by
    obtain ⟨C, X, hbound⟩ := hunt
    refine ⟨C, max X Xq, ?_⟩
    intro x hx q hq hqA χ hχ S hS hsep
    rw [initial_principal_sample_eq_t12929 x _ _ χ hq
      (hXq x ((le_max_right _ _).trans hx) q hqA) hχ S]
    exact hbound x ((le_max_left _ _).trans hx) S hS hsep
  sorry

/-- LEAF: Step 4 of 4, the upper height band for the upper half of the dyadic
index window. For principal characters of modulus at most `(log x)^A`, the
sum over any well spaced finite set of heights between `x^(1/4)` and
`x^(0.45 - 2 * ε / 3)` of the norm of the tapered rough sum over `(x, 2x]`
at positive height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large. -/
theorem leaf_initial_positive_principal_high_second
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
              (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Xq, hXq⟩ := eventually_atTop.mp (initial_log_modulus_below_cut_t12929 A)
  suffices hunt : ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ S : Finset ℝ,
      (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
        t ≤ x ^ (0.45 - 2 * ε / 3)) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
      (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) /
          (k : ℂ) ^ Thm4.half t‖) ≤
        C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) by
    obtain ⟨C, X, hbound⟩ := hunt
    refine ⟨C, max X Xq, ?_⟩
    intro x hx q hq hqA χ hχ S hS hsep
    rw [initial_principal_sample_eq_t12929 x _ _ χ hq
      (hXq x ((le_max_right _ _).trans hx) q hqA) hχ S]
    exact hbound x ((le_max_left _ _).trans hx) S hS hsep
  sorry

/-- Splitting a sum over an index interval `Ioc a c` at an intermediate
natural number `b`. -/
private lemma sum_Ioc_split_at (f : ℕ → ℂ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ k ∈ Finset.Ioc a c, f k) =
      (∑ k ∈ Finset.Ioc a b, f k) + (∑ k ∈ Finset.Ioc b c, f k) := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc,
    Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]

/-- Assembly of `leaf_initial_positive_principal` from the four sample
leaves. The integral is bounded by two well spaced sets of heights, each set
is split at `x^(1/4)`, the dyadic index interval is split at `⌊x⌋₊`, and the
four leaf bounds are added with the doubled constant. -/
theorem leaf_initial_positive_principal_split
    (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε) (hε10 : ε ≤ 1 / 10) : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ = 1 → (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)), ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) ≤ C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, X1, h1⟩ :=
    leaf_initial_positive_principal_low_first h4 ε hε hε10 A hA
  obtain ⟨C2, X2, h2⟩ :=
    leaf_initial_positive_principal_low_second h4 ε hε hε10 A hA
  obtain ⟨C3, X3, h3⟩ :=
    leaf_initial_positive_principal_high_first h4 ε hε hε10 A hA
  obtain ⟨C4, X4, h4b⟩ :=
    leaf_initial_positive_principal_high_second h4 ε hε hε10 A hA
  refine ⟨2 * (C1 + C2 + C3 + C4),
    max X1 (max X2 (max X3 (max X4 1))), ?_⟩
  intro x hx q hq hqA χ hχ
  have hx' : max X1 (max X2 (max X3 (max X4 1))) ≤ x := hx
  simp only [max_le_iff] at hx'
  obtain ⟨hX1, hX2, hX3, hX4, hx1⟩ := hx'
  let f : ℝ → ℝ := fun t : ℝ =>
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
        (k : ℂ) ^ Thm4.half t‖
  let F : ℝ := x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)
  have hc : Continuous f := by
    have hcont := Decomp312aSupplyAdd.integrand_continuous
      (fun (y : ℝ) (k : ℕ) => bump ((k : ℝ) / y) * lowerC1 y k) x 1 χ
    simpa only [f, one_mul] using hcont
  obtain ⟨S₁, S₂, hmem₁, hmem₂, hsep₁, hsep₂, hint⟩ :=
    Decomp528a.leaf_section4Block_integral_le_two_wellspaced_sums f hc
      (fun t => norm_nonneg _) (Real.exp (Real.log x ^ (1 / 3 : ℝ)))
      (x ^ (0.45 - 2 * ε / 3))
  have hboundS : ∀ S : Finset ℝ,
      (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
        t ≤ x ^ (0.45 - 2 * ε / 3)) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
      (∑ t ∈ S, f t) ≤ (C1 + C2 + C3 + C4) * F := by
    intro S hS hsep
    let N1 : ℝ → ℂ := fun t =>
      ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t
    let N2 : ℝ → ℂ := fun t =>
      ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t
    have hfloor1 : ⌊x / 2⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
    have hfloor2 : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
    have hhn : ∀ t : ℝ, f t ≤ ‖N1 t‖ + ‖N2 t‖ := by
      intro t
      rw [show f t = ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖ from rfl]
      rw [sum_Ioc_split_at
        (f := fun k => ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t) hfloor1 hfloor2]
      simpa only [N1, N2] using norm_add_le
        (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
          ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t)
        (∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
          ((bump ((k : ℝ) / x) * lowerC1 x k : ℝ) : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t)
    have hpair : ∀ T : Finset ℝ,
        (∑ t ∈ T, f t) ≤ (∑ t ∈ T, ‖N1 t‖) + (∑ t ∈ T, ‖N2 t‖) := by
      intro T
      calc
        (∑ t ∈ T, f t) ≤ ∑ t ∈ T, (‖N1 t‖ + ‖N2 t‖) :=
          Finset.sum_le_sum fun t _ => hhn t
        _ = (∑ t ∈ T, ‖N1 t‖) + (∑ t ∈ T, ‖N2 t‖) := Finset.sum_add_distrib
    let Slo : Finset ℝ := S.filter (fun t : ℝ => t ≤ x ^ (1 / 4 : ℝ))
    let Shi : Finset ℝ := S.filter (fun t : ℝ => ¬ t ≤ x ^ (1 / 4 : ℝ))
    have hSlo_range : ∀ t ∈ Slo,
        Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧ t ≤ x ^ (1 / 4 : ℝ) := by
      intro t ht
      exact ⟨(hS t (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩
    have hShi_range : ∀ t ∈ Shi,
        x ^ (1 / 4 : ℝ) ≤ t ∧ t ≤ x ^ (0.45 - 2 * ε / 3) := by
      intro t ht
      obtain ⟨htS, hnot⟩ := Finset.mem_filter.mp ht
      exact ⟨le_of_lt (not_le.mp hnot), (hS t htS).2⟩
    have hSlo_sep : ∀ s ∈ Slo, ∀ t ∈ Slo, s ≠ t → 1 ≤ |s - t| :=
      fun s hs t ht hne =>
        hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hne
    have hShi_sep : ∀ s ∈ Shi, ∀ t ∈ Shi, s ≠ t → 1 ≤ |s - t| :=
      fun s hs t ht hne =>
        hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hne
    have hSepS : (∑ t ∈ S, f t) = (∑ t ∈ Slo, f t) + (∑ t ∈ Shi, f t) :=
      (Finset.sum_filter_add_sum_filter_not S
        (fun t : ℝ => t ≤ x ^ (1 / 4 : ℝ)) f).symm
    have h1b : (∑ t ∈ Slo, ‖N1 t‖) ≤ C1 * F := by
      have hb := h1 x hX1 q hq hqA χ hχ Slo hSlo_range hSlo_sep
      simpa only [N1, F, mul_assoc] using hb
    have h2b : (∑ t ∈ Slo, ‖N2 t‖) ≤ C2 * F := by
      have hb := h2 x hX2 q hq hqA χ hχ Slo hSlo_range hSlo_sep
      simpa only [N2, F, mul_assoc] using hb
    have h3b : (∑ t ∈ Shi, ‖N1 t‖) ≤ C3 * F := by
      have hb := h3 x hX3 q hq hqA χ hχ Shi hShi_range hShi_sep
      simpa only [N1, F, mul_assoc] using hb
    have h4c : (∑ t ∈ Shi, ‖N2 t‖) ≤ C4 * F := by
      have hb := h4b x hX4 q hq hqA χ hχ Shi hShi_range hShi_sep
      simpa only [N2, F, mul_assoc] using hb
    rw [hSepS]
    calc
      (∑ t ∈ Slo, f t) + (∑ t ∈ Shi, f t)
          ≤ ((∑ t ∈ Slo, ‖N1 t‖) + (∑ t ∈ Slo, ‖N2 t‖)) +
            ((∑ t ∈ Shi, ‖N1 t‖) + (∑ t ∈ Shi, ‖N2 t‖)) :=
            add_le_add (hpair Slo) (hpair Shi)
      _ ≤ ((C1 * F + C2 * F) + (C3 * F + C4 * F)) :=
            add_le_add (add_le_add h1b h2b) (add_le_add h3b h4c)
      _ = (C1 + C2 + C3 + C4) * F := by ring
  have hS1 : (∑ t ∈ S₁, f t) ≤ (C1 + C2 + C3 + C4) * F :=
    hboundS S₁ hmem₁ hsep₁
  have hS2 : (∑ t ∈ S₂, f t) ≤ (C1 + C2 + C3 + C4) * F :=
    hboundS S₂ hmem₂ hsep₂
  calc
    (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
      f t) ≤ (∑ t ∈ S₁, f t) + (∑ t ∈ S₂, f t) := hint
    _ ≤ (C1 + C2 + C3 + C4) * F + (C1 + C2 + C3 + C4) * F :=
          add_le_add hS1 hS2
    _ = 2 * (C1 + C2 + C3 + C4) * x ^ (1 / 2 : ℝ) *
          Real.log x ^ (-A) := by
          simp only [F]
          ring

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208
