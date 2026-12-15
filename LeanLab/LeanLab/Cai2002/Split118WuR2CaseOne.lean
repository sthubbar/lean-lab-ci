/-
Split of the HARD LEAF `leaf_wu_R2_block_case_one`, Split118WuR2Block.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, pages 119 and 120. ROUTE BURST burst-20261211,
session S1, KEEP GOING on target Cai2002, part p3 of claude/Cai2002-S1-b1211.

Case I of relation 3.8, L at most x^(1/2 + epsilon), epsilon small. Wu page 119 first removes the
restriction (n, m) = 1 in E_m by relation 3.5, giving E'_m, the same sum without (n, m) = 1, at a
cost O(Q' y L^(-A-5)); then cuts l into O(log x) dyadic ranges [L', 2L'), relation 3.9, the sum
E''_m with L' at most l < 2L'; page 120 bounds each E''_m by Heath-Brown's identity 3.10 with
k = 4 and the sums S_j, relation 3.11.

* LEAF `leaf_wu_R2_case_one_coprime_removal`, class MEDIUM: the removal by relation 3.5.
* LEAF `leaf_wu_R2_case_one_dyadic_l`, class HARD: the bound for the l range 2^j at most l below
  2^(j+1), L' = 2^j, Q' y L^(-A-6), Wu pages 120 and 121, relations 3.10 and 3.11.
* PROVED `wu_R2_case_one_of_parts`: the exact statement of `leaf_wu_R2_block_case_one`, relation
  3.9, from the two LEAFs.

QUESTION, carried from part p6 of burst-20261210: m, h, z may depend on chi.

No definitions added; E'_m and E''_m are written out. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2Block

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/- The statement of `leaf_wu_R2_block_case_one` is declared once, in Split118WuR2Block.lean,
which this module imports. The byte identical copy that stood here was a duplicate declaration
and made this module fail to build, so it is not repeated. The two LEAFs below cut the same
statement along relation 3.9. -/


-- Private helper copies of the relations 3.5 removal-count proof shipped in
-- Split118WuR2RemovalCount.lean and Split118WuR2Removal.lean. They stand above the leaf
-- because this module cannot import those modules (they import this one).
/-- LEAF: Wu 1993 page 119, relation 3.5, the l count: for x at least 2, L at most x,
x/2 < z and 0 at most h, and every n, the number of l in [1, L] with z < l n at most z + h is at
most 2 h L / x + 1. For n = 0 there is no such l; for n at least 1 the l lie in an interval of
length h / n, and such an l exists only if n > z / L, at least x / (2L), so h / n is at most
2 h L / x. Class EASY. -/
private theorem priv_removal_l_count :
    ∀ x : ℝ, 2 ≤ x → ∀ L : ℕ, (L : ℝ) ≤ x → ∀ z h : ℝ, x / 2 < z → 0 ≤ h → ∀ n : ℕ,
      (((Icc 1 L).filter (fun l =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℝ) ≤ 2 * h * L / x + 1 := by
  intro x hx L hLx z h hz hh n
  classical
  set A : Finset ℕ := (Icc 1 L).filter (fun l =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hA
  change (A.card : ℝ) ≤ 2 * h * L / x + 1
  have hxpos : 0 < x := by linarith
  by_cases hA0 : A = ∅
  · rw [hA0]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
    have hmem : ∀ l ∈ A, 1 ≤ l ∧ l ≤ L ∧
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h := by
      intro l hl
      rw [hA, Finset.mem_filter, Finset.mem_Icc] at hl
      exact ⟨hl.1.1, hl.1.2, hl.2.1, hl.2.2⟩
    obtain ⟨l0, hl0⟩ := hne
    have hne : A.Nonempty := ⟨l0, hl0⟩
    have hl0p := hmem l0 hl0
    have hzpos : 0 < z := by linarith
    have hLpos_nat : 0 < L := by omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos_nat
    have hhpos : 0 < h := by linarith [hl0p.2.2.1, hl0p.2.2.2]
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · subst hn0
        simp at hl0p
        linarith
      · exact hnpos
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hl0_le_L : (l0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hl0p.2.1
    have hl0n : ((l0 * n : ℕ) : ℝ) = (l0 : ℝ) * (n : ℝ) := by
      push_cast; ring
    have hx2Ln : x < 2 * (L : ℝ) * (n : ℝ) := by
      have hle : (l0 : ℝ) * (n : ℝ) ≤ (L : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hl0_le_L hnR.le
      rw [hl0n] at hl0p
      linarith [hl0p.2.2.1, hle]
    have hspacing : ∀ l₁ ∈ A, ∀ l₂ ∈ A, l₁ < l₂ →
        ((l₂ : ℝ) - (l₁ : ℝ)) * (n : ℝ) < h := by
      intro l₁ hl₁ l₂ hl₂ hlt
      have h1 := hmem l₁ hl₁
      have h2 := hmem l₂ hl₂
      have hcast : ((l₂ : ℝ) - (l₁ : ℝ)) * (n : ℝ) =
          ((l₂ * n : ℕ) : ℝ) - ((l₁ * n : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      linarith [h1.2.2.1, h2.2.2.2]
    set a := A.min' hne
    set b := A.max' hne
    have ha_mem : a ∈ A := Finset.min'_mem A hne
    have hb_mem : b ∈ A := Finset.max'_mem A hne
    have hab : a ≤ b := Finset.min'_le_max' A hne
    have hsub : A ⊆ Finset.Icc a b := by
      intro l hl
      rw [Finset.mem_Icc]
      exact ⟨Finset.min'_le A l hl, Finset.le_max' A l hl⟩
    have hcard_le : (A.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by
      have hcard_nat : A.card ≤ (Finset.Icc a b).card :=
        Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard_nat
      have hba1 : a ≤ b + 1 := by omega
      have hcast : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
        rw [Nat.cast_sub hba1, Nat.cast_add, Nat.cast_one]
        ring
      rw [← hcast]
      exact_mod_cast hcard_nat
    have hspan : ((b : ℝ) - (a : ℝ)) * (n : ℝ) < h := by
      rcases lt_or_eq_of_le hab with hlt | heq
      · exact hspacing a ha_mem b hb_mem hlt
      · have hba0 : (b : ℝ) - (a : ℝ) = 0 := by rw [heq]; ring
        rw [hba0, zero_mul]
        exact hhpos
    have hba_lt : (b : ℝ) - (a : ℝ) < h / (n : ℝ) := by
      rw [lt_div_iff₀ hnR]
      exact hspan
    have hinv : 1 / (n : ℝ) ≤ 2 * (L : ℝ) / x := by
      rw [div_le_div_iff₀ hnR hxpos]
      nlinarith [hx2Ln]
    have hmul : h / (n : ℝ) ≤ 2 * h * (L : ℝ) / x := by
      calc h / (n : ℝ) = h * (1 / (n : ℝ)) := by ring
        _ ≤ h * (2 * (L : ℝ) / x) := mul_le_mul_of_nonneg_left hinv hh
        _ = 2 * h * (L : ℝ) / x := by ring
    calc (A.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := hcard_le
      _ ≤ h / (n : ℝ) + 1 := by linarith
      _ ≤ 2 * h * (L : ℝ) / x + 1 := by linarith

/-- LEAF: Wu 1993 page 119, relation 3.5, the prime powers: for m at least 1 and every N, the sum
over n at most N with (n, m) > 1 of Lambda(n) is at most omega(m) log (N + 1). Lambda(n) > 0
with (n, m) > 1 means n = p^k with p | m, and every such n at most N divides
M = the product over p | m of p^(log_p N), so the sum is at most the sum of Lambda over the

divisors of M, log M, at most omega(m) log (N + 1). Class EASY. -/
private theorem priv_removal_prime_power_sum :
    ∀ m N : ℕ, 1 ≤ m →
      ∑ n ∈ (range (N + 1)).filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n ≤
        (m.primeFactors.card : ℝ) * Real.log (N + 1) := by
  intro m N hm
  classical
  set S : Finset ℕ := (range (N + 1)).filter (fun n => ¬ n.Coprime m) with hS
  set M : ℕ := ∏ p ∈ m.primeFactors, p ^ Nat.log p (N + 1) with hM
  have hmne : m ≠ 0 := by omega
  have hMne : M ≠ 0 := by
    rw [hM]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hfilter : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S.filter (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_filter_of_ne (s := S)
      (f := fun n => ArithmeticFunction.vonMangoldt n) (p := fun n => IsPrimePow n) ?_
    intro n _ hnz
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnz
  have hsub : S.filter (fun n => IsPrimePow n) ⊆ M.divisors := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnS, hnP⟩ := hn
    rw [hS, Finset.mem_filter] at hnS
    obtain ⟨hnrange, hnnotcop⟩ := hnS
    rw [Finset.mem_range] at hnrange
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hnP
    have hnotcop' : ¬ Nat.Coprime p m := by
      intro hc
      apply hnnotcop
      rw [Nat.coprime_pow_left_iff hk]
      exact hc
    have hpm : p ∣ m := by
      by_contra hndvd
      exact hnotcop' ((hp.coprime_iff_not_dvd).mpr hndvd)
    have hp_mem : p ∈ m.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hp, hpm, hmne⟩
    have hklog : k ≤ Nat.log p (N + 1) :=
      Nat.le_log_of_pow_le hp.one_lt (by omega : p ^ k ≤ N + 1)
    have hdvd : p ^ k ∣ M := by
      refine (pow_dvd_pow p hklog).trans ?_
      rw [hM]
      exact Finset.dvd_prod_of_mem (fun q => q ^ Nat.log q (N + 1)) hp_mem
    rw [Nat.mem_divisors]
    exact ⟨hdvd, hMne⟩
  have hsum_le : ∑ n ∈ S.filter (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n ≤
      Real.log (M : ℝ) := by
    calc ∑ n ∈ S.filter (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ M.divisors, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Real.log (M : ℝ) := ArithmeticFunction.vonMangoldt_sum
  have hlogM : Real.log (M : ℝ) =
      ∑ p ∈ m.primeFactors, (Nat.log p (N + 1) : ℝ) * Real.log (p : ℝ) := by
    have hcast : (M : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ Nat.log p (N + 1)) := by
      rw [hM, Nat.cast_prod]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      simp only [Nat.cast_pow]
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl (fun p hp => ?_)
      exact Real.log_pow (p : ℝ) (Nat.log p (N + 1))
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hlogM_bound : Real.log (M : ℝ) ≤
      (m.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 1) := by
    rw [hlogM]
    calc ∑ p ∈ m.primeFactors, (Nat.log p (N + 1) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ m.primeFactors, Real.log ((N : ℝ) + 1) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hpprime := Nat.prime_of_mem_primeFactors hp
          have hpow_le_nat : p ^ Nat.log p (N + 1) ≤ N + 1 :=
            Nat.pow_log_le_self p (by omega : N + 1 ≠ 0)
          have hpow_le : ((p : ℝ) ^ Nat.log p (N + 1)) ≤ ((N : ℝ) + 1) := by
            exact_mod_cast hpow_le_nat
          have hppos : 0 < (p : ℝ) := by exact_mod_cast hpprime.pos
          have hle := Real.log_le_log (pow_pos hppos _) hpow_le
          simpa only [Real.log_pow] using hle
      _ = (m.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfilter]
  exact hsum_le.trans hlogM_bound


/-- Wu 1993 page 119, the removal count behind relation 3.5, assembled from the two helpers
above by `wu_removal_count_of_parts` of Split118WuR2RemovalCount.lean. -/
private theorem priv_removal_count_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ m L : ℕ, 1 ≤ m → (m : ℝ) ≤ x → (L : ℝ) ≤ x →
      ∀ z h : ℝ, x / 2 < z → z ≤ x → 0 ≤ h → h ≤ x →
        ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n ≤ C * Real.log x ^ 3 * (h * L / x + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c3 : ℝ := 1 + Real.log 3 / Real.log 2 with hc3
  have hc3pos : 0 < c3 := by have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); positivity
  refine ⟨2 * c3 / Real.log 2 ^ 2, by positivity, ?_⟩
  intro x hx m L hm hmx hLx z h hz1 hz2 hh0 hhx
  have hxpos : 0 < x := by linarith
  have hLx2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLpos : 0 < Real.log x := lt_of_lt_of_le hlog2 hLx2
  set N : ℕ := ⌊z + h⌋₊ with hN
  set W : ℕ → Finset ℕ := fun l => (range (N + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hW
  set P : ℕ → ℕ → Prop := fun l n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h
    with hP
  set S := (range (N + 1)).filter (fun n => ¬ n.Coprime m) with hS
  -- swap the sums
  have hswap : ∑ l ∈ Icc 1 L, ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m),
        ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n *
        (((Icc 1 L).filter (fun l => P l n)).card : ℝ) := by
    have e1 : ∀ l, ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m),
        ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ S, if P l n then ArithmeticFunction.vonMangoldt n else 0 := by
      intro l
      rw [hW, hS, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases h1 : P l n <;> by_cases h2 : n.Coprime m <;> simp_all [hP]
    simp_rw [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcnt : ∀ n, (((Icc 1 L).filter (fun l => P l n)).card : ℝ) ≤ 2 * h * L / x + 1 :=
    fun n => priv_removal_l_count x hx L hLx z h hz1 hh0 n
  have hsum := priv_removal_prime_power_sum m N hm
  -- omega(m) at most log x / log 2
  have homega : (m.primeFactors.card : ℝ) ≤ Real.log x / Real.log 2 := by
    have h2 : 2 ^ m.primeFactors.card ≤ m := by
      calc 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := Finset.pow_card_le_prod _ _ _
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
    have h2r : (2 : ℝ) ^ m.primeFactors.card ≤ x :=
      (by exact_mod_cast h2 : ((2 : ℝ) ^ m.primeFactors.card) ≤ m).trans hmx
    have := Real.log_le_log (by positivity) h2r
    rw [Real.log_pow] at this
    rw [le_div_iff₀ hlog2]; exact this
  -- log (N + 1) at most c3 log x
  have hN1 : Real.log ((N : ℝ) + 1) ≤ c3 * Real.log x := by
    have hNle : (N : ℝ) ≤ z + h := Nat.floor_le (by linarith)
    have h3x : (N : ℝ) + 1 ≤ 3 * x := by linarith
    have hNpos : (0 : ℝ) < N + 1 := by positivity
    calc Real.log ((N : ℝ) + 1) ≤ Real.log (3 * x) := Real.log_le_log hNpos h3x
      _ = Real.log 3 + Real.log x := Real.log_mul (by norm_num) hxpos.ne'
      _ ≤ c3 * Real.log x := by
          rw [hc3]
          have : Real.log 3 ≤ Real.log 3 / Real.log 2 * Real.log x := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
            exact mul_le_mul_of_nonneg_left hLx2 (Real.log_nonneg (by norm_num))
          nlinarith
  have hΛS : 0 ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hfac : 0 ≤ 2 * h * L / x + 1 := by positivity
  rw [hswap]
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * (((Icc 1 L).filter (fun l => P l n)).card : ℝ)
      ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * (2 * h * L / x + 1) :=
        Finset.sum_le_sum (fun n _ =>
          mul_le_mul_of_nonneg_left (hcnt n) ArithmeticFunction.vonMangoldt_nonneg)
    _ = (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) * (2 * h * L / x + 1) := by
        rw [Finset.sum_mul]
    _ ≤ ((m.primeFactors.card : ℝ) * Real.log (N + 1)) * (2 * h * L / x + 1) :=
        mul_le_mul_of_nonneg_right hsum hfac
    _ ≤ (Real.log x / Real.log 2 * (c3 * Real.log x)) * (2 * (h * L / x + 1)) := by
        have hlogN1 : 0 ≤ Real.log ((N : ℝ) + 1) :=
          Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
        have hA : (m.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 1) ≤
            Real.log x / Real.log 2 * (c3 * Real.log x) :=
          mul_le_mul homega hN1 hlogN1 (by positivity)
        have hB : 2 * h * L / x + 1 ≤ 2 * (h * L / x + 1) := by
          have : 0 ≤ h * L / x := by positivity
          have e : 2 * h * L / x = 2 * (h * L / x) := by ring
          linarith
        exact mul_le_mul hA hB hfac (by positivity)
    _ = 2 * c3 / Real.log 2 ^ 2 * (Real.log 2 * Real.log x ^ 2) * (h * L / x + 1) := by
        field_simp
    _ ≤ 2 * c3 / Real.log 2 ^ 2 * Real.log x ^ 3 * (h * L / x + 1) := by
        have hk : 0 ≤ 2 * c3 / Real.log 2 ^ 2 := by positivity
        have hq : 0 ≤ h * L / x + 1 := by positivity
        have : Real.log 2 * Real.log x ^ 2 ≤ Real.log x ^ 3 := by
          rw [pow_succ]; nlinarith [sq_nonneg (Real.log x)]
        nlinarith [mul_le_mul_of_nonneg_left this hk]

/-- The number of characters mod f in a filter is at most phi(f), as `wu_prim_card_le` of
Split118WuR2Small.lean. -/
private theorem priv_char_card_le (f : ℕ) (hf : 1 ≤ f) (P : DirichletCharacter ℂ f → Prop)
    [DecidablePred P] :
    (((univ : Finset (DirichletCharacter ℂ f)).filter P).card : ℝ) ≤ f.totient := by
  have : NeZero f := ⟨by omega⟩
  have h1 := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ f)) P
  have h2 : (univ : Finset (DirichletCharacter ℂ f)).card = f.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
  exact_mod_cast h2 ▸ h1

/-- Wu 1993 page 119, relation 3.5 pointwise: |E_m(z, h, chi)| is at most |E'_m(z, h, chi)|,
the sum without (n, m) = 1, plus the sum over l at most L and n with (n, m) > 1 of Lambda(n). -/
private theorem priv_R2_removal_pointwise (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (L m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    ‖wuEm g L m χ z h‖ ≤
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
        ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n := by
  set W : ℕ → Finset ℕ := fun l => (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hW
  set a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with ha
  set T := (Icc 1 L).filter (fun l => l.Coprime m) with hT
  have hE : wuEm g L m χ z h = ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (W l).filter (fun n => n.Coprime m), a n := by
    unfold wuEm
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hW, Finset.filter_filter]
    simp only [and_assoc]
    rfl
  have hsplit : ∀ l, ∑ n ∈ W l, a n = ∑ n ∈ (W l).filter (fun n => n.Coprime m), a n +
      ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n :=
    fun l => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  set R := ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n
  have hE' : ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ W l, a n = wuEm g L m χ z h + R := by
    rw [hE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hsplit l, mul_add]
  have hR : ‖R‖ ≤ ∑ l ∈ Icc 1 L, ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m),
      ArithmeticFunction.vonMangoldt n := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun l => l.Coprime m) (Icc 1 L)) ?_).trans' ?_
    · intro l _ _
      exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    · refine Finset.sum_le_sum (fun l _ => ?_)
      rw [norm_mul, norm_mul]
      have hgl : ‖(g l : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg l
      have hχl : ‖χ (l : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hin : ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ ≤
          ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
        rw [ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
          (DirichletCharacter.norm_le_one χ _)
      have h0 : 0 ≤ ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ := norm_nonneg _
      calc ‖(g l : ℂ)‖ * ‖χ (l : ZMod f)‖ * ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖
          ≤ 1 * 1 * ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ := by
            gcongr
        _ ≤ _ := by rw [one_mul, one_mul]; exact hin
  have : wuEm g L m χ z h = ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ W l, a n - R := by
    rw [hE']; ring
  rw [this]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hR)
/-- Symmetric form of the relation 3.5 removal: the n sum without the restriction
(n, m) = 1 is at most |wuEm| plus the sum over n with (n, m) > 1 of Lambda(n). -/
private theorem priv_R2_unrestricted_pointwise (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (L m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      ‖wuEm g L m χ z h‖ +
        ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n := by
  set W : ℕ → Finset ℕ := fun l => (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hW
  set a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with ha
  set T := (Icc 1 L).filter (fun l => l.Coprime m) with hT
  have hE : wuEm g L m χ z h = ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (W l).filter (fun n => n.Coprime m), a n := by
    unfold wuEm
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hW, Finset.filter_filter]
    simp only [and_assoc]
    rfl
  have hsplit : ∀ l, ∑ n ∈ W l, a n = ∑ n ∈ (W l).filter (fun n => n.Coprime m), a n +
      ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n :=
    fun l => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  set R := ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n
  have hE' : ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ W l, a n = wuEm g L m χ z h + R := by
    rw [hE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hsplit l, mul_add]
  have hR : ‖R‖ ≤ ∑ l ∈ Icc 1 L, ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m),
      ArithmeticFunction.vonMangoldt n := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun l => l.Coprime m) (Icc 1 L)) ?_).trans' ?_
    · intro l _ _
      exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    · refine Finset.sum_le_sum (fun l _ => ?_)
      rw [norm_mul, norm_mul]
      have hgl : ‖(g l : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg l
      have hχl : ‖χ (l : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hin : ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ ≤
          ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
        rw [ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
          (DirichletCharacter.norm_le_one χ _)
      have h0 : 0 ≤ ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ := norm_nonneg _
      calc ‖(g l : ℂ)‖ * ‖χ (l : ZMod f)‖ * ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖
          ≤ 1 * 1 * ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ := by
            gcongr
        _ ≤ _ := by rw [one_mul, one_mul]; exact hin
  rw [hE']
  exact (norm_add_le _ _).trans (add_le_add le_rfl hR)

/-- Splitting off the dyadic l condition `Nat.log 2 l = j` into the coefficient. -/
private lemma priv_log_filter_sum_eq (g : ℕ → ℝ) (F : ℕ → ℂ) (L m j : ℕ) :
    (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m ∧ Nat.log 2 l = j),
        (g l : ℂ) * F l) =
      ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
        (((if Nat.log 2 l = j then g l else 0 : ℝ) : ℂ)) * F l := by
  classical
  rw [show (Icc 1 L).filter (fun l => l.Coprime m ∧ Nat.log 2 l = j) =
      ((Icc 1 L).filter (fun l => l.Coprime m)).filter (fun l => Nat.log 2 l = j) by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc]
    tauto]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases h : Nat.log 2 l = j <;> simp [h]

open Classical in
/-- LEAF: Wu 1993 page 119, case I, the removal of (n, m) = 1 by relation 3.5: for each l the
n sum over z < l n at most z + h with (n, m) = 1 differs from the sum without that restriction
only on prime powers n = p^k with p | m, and for each such p^k there are at most h / p^k + 1
values of l with z < l p^k at most z + h; since p^k > z / L at least x / (2L), the total over the
block of conductors Q' < f at most 2Q' and the primitive chi mod f is
O(Q'^2 log^3 x (y L / x + 1)), which is O(Q' y L^(-A-5)) as Q' L is at most x^(1 - delta) for
theta at most 4/5 + 4 epsilon/5 and epsilon at most 1/100. Holds for every B > 0. Class MEDIUM. -/
theorem leaf_wu_R2_case_one_coprime_removal :
    ∀ θ ε A : ℝ, 0 < ε → ε ≤ 1 / 100 → 3 / 5 + ε ≤ θ → θ ≤ 4 / 5 + 4 * ε / 5 → θ ≤ 1 → 0 < A →
      ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hε1 hθ hθc hθ1 hA B hB
  obtain ⟨C, hC, HC⟩ := priv_removal_count_aux
  have hlo := (isLittleO_log_rpow_rpow_atTop (A + 8) (show (0 : ℝ) < 1 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 / (8 * C) by positivity)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨1, one_pos, max x1 (Real.exp 1), ?_⟩
  intro x hx g hg M H Z hMHZ Q' hQ'1 hQQ
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hx1' : 1 ≤ x := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx2 : 2 ≤ x := by have := Real.add_one_le_exp (1 : ℝ); have := Real.exp_one_gt_d9; linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hLB : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB.le
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  have hLLle : (LL : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hLLx : (LL : ℝ) ≤ x := hLLle.trans (by
    calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
      _ = x := Real.rpow_one x)
  have hQx : Q' ≤ x ^ (θ - 1 / 2) := hQQ.trans (div_le_self (Real.rpow_nonneg hxpos.le _) hLB)
  set Blk := (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
    (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q') with hBlk
  set Prim : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive) with hPrim
  set D : ℝ := C * Real.log x ^ 3 * (x ^ θ * LL / x + 1) with hD
  -- the count for each pair
  have hcount : ∀ f ∈ Blk, ∀ χ ∈ Prim f,
      ∑ l ∈ Icc 1 LL, ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ)).filter
              (fun n => ¬ n.Coprime (M f χ)),
            ArithmeticFunction.vonMangoldt n ≤ D := by
    intro f _ χ _
    obtain ⟨hM1, hMQ, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    have hMx : (M f χ : ℝ) ≤ x := hMQ.trans
      ((div_le_self (Real.rpow_nonneg hxpos.le _) hLB).trans
        (by calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
              _ = x := Real.rpow_one x))
    have hHx : H f χ ≤ x := hHy.trans (by
      calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1' hθ1
        _ = x := Real.rpow_one x)
    refine (HC x hx2 (M f χ) LL hM1 hMx hLLx (Z f χ) (H f χ) hZ1 hZ2 hH0 hHx).trans ?_
    rw [hD]
    have : H f χ * LL / x ≤ x ^ θ * LL / x := by
      gcongr
    have h3 : 0 ≤ C * Real.log x ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h3
  -- the number of pairs is at most 4 Q'^2
  have hpairs : ∑ f ∈ Blk, ((Prim f).card : ℝ) ≤ 4 * Q' ^ 2 := by
    have hsub : Blk ⊆ Icc 1 ⌊2 * Q'⌋₊ := by
      intro f hf
      rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
      rw [Finset.mem_Icc]
      refine ⟨by omega, Nat.le_floor hf.2.2⟩
    have hcard : (Blk.card : ℝ) ≤ 2 * Q' := by
      refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by linarith)
    calc ∑ f ∈ Blk, ((Prim f).card : ℝ) ≤ ∑ f ∈ Blk, 2 * Q' := by
          refine Finset.sum_le_sum (fun f hf => ?_)
          rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
          refine (priv_char_card_le f (by omega) _).trans ?_
          exact (Nat.cast_le.mpr (Nat.totient_le f)).trans hf.2.2
      _ = Blk.card * (2 * Q') := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * Q' * (2 * Q') := mul_le_mul_of_nonneg_right hcard (by linarith)
      _ = 4 * Q' ^ 2 := by ring
  -- the pointwise removal summed
  have hsum : ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖wuEm g LL (M f χ) χ (Z f χ) (H f χ)‖ ≤
      ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
      ∑ f ∈ Blk, ((Prim f).card : ℝ) * D := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun f hf => ?_)
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun χ hχ => ?_)
    exact (priv_R2_removal_pointwise g hg LL (M f χ) χ (Z f χ) (H f χ)).trans
      (add_le_add le_rfl (hcount f hf χ hχ))
  -- the error is at most Q' x^theta / log x ^ (A + 5)
  have hD0 : 0 ≤ D := by positivity
  have hQLL : Q' * LL ≤ x ^ ((9 : ℝ) / 10) := by
    calc Q' * LL ≤ x ^ (θ - 1 / 2) * x ^ ((5 * θ - 3) / 2 - ε) :=
          mul_le_mul hQx hLLle (Nat.cast_nonneg _) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ ((θ - 1 / 2) + ((5 * θ - 3) / 2 - ε)) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ ((9 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have hsplit10 : x ^ ((9 : ℝ) / 10) = x * x ^ (-(1 : ℝ) / 10) := by
    rw [← Real.rpow_one_add' hxpos.le (by norm_num)]; norm_num
  have hpos10 : 0 < x ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hxpos _
  have hinv10 : x ^ (-(1 : ℝ) / 10) = 1 / x ^ ((1 : ℝ) / 10) := by
    rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring, Real.rpow_neg hxpos.le]
    exact (one_div _).symm
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos _
  have hQ'x : Q' ≤ x ^ θ * x ^ (-(1 : ℝ) / 10) := by
    refine hQx.trans ?_
    rw [← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have hkey : Q' * (x ^ θ * LL / x + 1) ≤ 2 * x ^ θ * x ^ (-(1 : ℝ) / 10) := by
    have h1 : Q' * (x ^ θ * LL / x) ≤ x ^ θ * x ^ (-(1 : ℝ) / 10) := by
      rw [show Q' * (x ^ θ * LL / x) = x ^ θ * (Q' * LL) / x by ring]
      rw [div_le_iff₀ hxpos]
      calc x ^ θ * (Q' * LL) ≤ x ^ θ * x ^ ((9 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hQLL hxθ.le
        _ = x ^ θ * x ^ (-(1 : ℝ) / 10) * x := by rw [hsplit10]; ring
    nlinarith
  have hlog : Real.log x ^ (A + 8) ≤ 1 / (8 * C) * x ^ ((1 : ℝ) / 10) := by
    have := hx1 x ((le_max_left _ _).trans hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg hpos10.le] at this
    exact this
  have hpow : Real.log x ^ (A + 8) = Real.log x ^ 3 * Real.log x ^ (A + 5) := by
    rw [show A + 8 = ((3 : ℕ) : ℝ) + (A + 5) by push_cast; ring, Real.rpow_add hLpos,
      Real.rpow_natCast]
  have hP5 : 0 < Real.log x ^ (A + 5) := Real.rpow_pos_of_pos hLpos _
  have herr : ∑ f ∈ Blk, ((Prim f).card : ℝ) * D ≤ 1 * Q' * x ^ θ / log x ^ (A + 5) := by
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hpairs hD0).trans ?_
    rw [hD, one_mul, le_div_iff₀ hP5]
    have hQ0 : 0 ≤ Q' := by linarith
    calc 4 * Q' ^ 2 * (C * Real.log x ^ 3 * (x ^ θ * LL / x + 1)) * Real.log x ^ (A + 5)
        = 4 * C * Q' * (Q' * (x ^ θ * LL / x + 1)) * (Real.log x ^ 3 * Real.log x ^ (A + 5)) := by
          ring
      _ ≤ 4 * C * Q' * (2 * x ^ θ * x ^ (-(1 : ℝ) / 10)) *
            (1 / (8 * C) * x ^ ((1 : ℝ) / 10)) := by
          rw [← hpow]
          gcongr
      _ = Q' * x ^ θ * (x ^ (-(1 : ℝ) / 10) * x ^ ((1 : ℝ) / 10)) := by
          field_simp
          norm_num
      _ = Q' * x ^ θ := by
          rw [hinv10, one_div, inv_mul_cancel₀ hpos10.ne', mul_one]
  exact hsum.trans (add_le_add le_rfl herr)

open Classical in
/-- LEAF: Wu 1993 pages 120 and 121, case I, the dyadic piece E''_m of relation 3.9 with
L' = 2^j at most L: the sum over the block Q' < f at most 2Q', f at most Q, F at most Q' at most
Q, and the primitive chi mod f of |E''_m(z, h, chi)|, l in [L', 2L') with (l, m) = 1, no
restriction on n, is O(Q' y L^(-A-6)). Wu's proof: Heath-Brown's identity 3.10 with k = 4 and
X = (2x/L')^(1/4) writes the n sum as a combination of the sums S_j, j = 1 to 4, with the
coefficient g_m(l) = g(l) 1_{(l, m) = 1}, and relation 3.11 bounds each S_j by the hybrid large
sieve, Perelli, Pintz and Salerno. Here m, h, z may depend on chi, the QUESTION of the file
header. Class HARD. -/
theorem leaf_wu_R2_case_one_dyadic_l :
    ∀ θ ε A : ℝ, 0 < ε → ε ≤ 1 / 100 → 3 / 5 + ε ≤ θ → θ ≤ 4 / 5 + 4 * ε / 5 → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
              (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  intro θ ε A hε hε1 hθ hθc hθ1 hA
  obtain ⟨B, hB, r, hr, K0, hK0, x1, Hblk⟩ :=
    leaf_wu_R2_block_case_one θ ε (A + 1) hε hε1 hθ hθc hθ1 (by linarith)
  obtain ⟨C, hC, HC⟩ := priv_removal_count_aux
  have hlo := (isLittleO_log_rpow_rpow_atTop (A + 1 + 8)
    (show (0 : ℝ) < 1 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 / (8 * C) by positivity)
  obtain ⟨x2, hx2⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨B, hB, r, hr, K0 + 1, by linarith, max (max x1 x2) (Real.exp 1), ?_⟩
  intro x hx g hg M H Z hMHZ Q' hQ'log hQ'hi j _hj
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hx1nat : 1 ≤ x := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx2nat : 2 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ); have := Real.exp_one_gt_d9; linarith
  have hx1' : x1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2' : x2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hLB : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB.le
  have hQ'1 : 1 ≤ Q' := (Real.one_le_rpow hL1 hr.le).trans hQ'log
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  have hLLle : (LL : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hLLx : (LL : ℝ) ≤ x := hLLle.trans (by
    calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1nat (by linarith)
      _ = x := Real.rpow_one x)
  have hQx : Q' ≤ x ^ (θ - 1 / 2) :=
    hQ'hi.trans (div_le_self (Real.rpow_nonneg hxpos.le _) hLB)
  set Blk := (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
    (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q') with hBlk
  set Prim : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive) with hPrim
  set D : ℝ := C * Real.log x ^ 3 * (x ^ θ * LL / x + 1) with hD
  set gj : ℕ → ℝ := fun l => if Nat.log 2 l = j then g l else 0 with hgjdef
  have hgj : ∀ n, |gj n| ≤ 1 := by
    intro n
    simp only [hgjdef]
    split_ifs with h
    · exact hg n
    · simp
  -- block case one applied to the dyadic l coefficient gj
  have hblk := Hblk x hx1' gj hgj M H Z hMHZ Q' hQ'log hQ'hi
  have hexp : (A + 1) + 5 = A + 6 := by ring
  rw [hexp] at hblk
  -- the count for each pair
  have hcount : ∀ f ∈ Blk, ∀ χ ∈ Prim f,
      ∑ l ∈ Icc 1 LL, ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ)).filter
              (fun n => ¬ n.Coprime (M f χ)),
            ArithmeticFunction.vonMangoldt n ≤ D := by
    intro f _ χ _
    obtain ⟨hM1, hMQ, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    have hMx : (M f χ : ℝ) ≤ x := hMQ.trans
      ((div_le_self (Real.rpow_nonneg hxpos.le _) hLB).trans
        (by calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1nat (by linarith)
              _ = x := Real.rpow_one x))
    have hHx : H f χ ≤ x := hHy.trans (by
      calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1nat hθ1
        _ = x := Real.rpow_one x)
    refine (HC x hx2nat (M f χ) LL hM1 hMx hLLx (Z f χ) (H f χ) hZ1 hZ2 hH0 hHx).trans ?_
    rw [hD]
    have : H f χ * LL / x ≤ x ^ θ * LL / x := by gcongr
    have h3 : 0 ≤ C * Real.log x ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h3
  -- the number of pairs is at most 4 Q'^2
  have hpairs : ∑ f ∈ Blk, ((Prim f).card : ℝ) ≤ 4 * Q' ^ 2 := by
    have hsub : Blk ⊆ Icc 1 ⌊2 * Q'⌋₊ := by
      intro f hf
      rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
      rw [Finset.mem_Icc]
      refine ⟨by omega, Nat.le_floor hf.2.2⟩
    have hcard : (Blk.card : ℝ) ≤ 2 * Q' := by
      refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by linarith)
    calc ∑ f ∈ Blk, ((Prim f).card : ℝ) ≤ ∑ f ∈ Blk, 2 * Q' := by
          refine Finset.sum_le_sum (fun f hf => ?_)
          rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
          refine (priv_char_card_le f (by omega) _).trans ?_
          exact (Nat.cast_le.mpr (Nat.totient_le f)).trans hf.2.2
      _ = Blk.card * (2 * Q') := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * Q' * (2 * Q') := mul_le_mul_of_nonneg_right hcard (by linarith)
      _ = 4 * Q' ^ 2 := by ring
  -- replace the dyadic filter by the zero-extended coefficient gj
  have hterm : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      (∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
        (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) =
      (∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
        (gj l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
    intro f χ
    rw [show (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j) =
        ((Icc 1 LL).filter (fun l => l.Coprime (M f χ))).filter
          (fun l => Nat.log 2 l = j) by
      ext l
      simp only [Finset.mem_filter, Finset.mem_Icc]
      tauto]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    by_cases h : Nat.log 2 l = j
    · have hgjval : gj l = g l := by rw [hgjdef]; simp [h]
      simp [h, hgjval]
    · have hgjval : gj l = 0 := by rw [hgjdef]; simp [h]
      simp [h, hgjval]
  -- pointwise symmetric removal bound summed over the block
  have hsum : (∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) ≤
      ∑ f ∈ Blk, ∑ χ ∈ Prim f, ‖wuEm gj LL (M f χ) χ (Z f χ) (H f χ)‖ +
      ∑ f ∈ Blk, ((Prim f).card : ℝ) * D := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun f hf => ?_)
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun χ hχ => ?_)
    calc
      ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖
          = ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
              (gj l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ := by
            rw [hterm f χ]
      _ ≤ ‖wuEm gj LL (M f χ) χ (Z f χ) (H f χ)‖ +
            ∑ l ∈ Icc 1 LL, ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ)).filter
                  (fun n => ¬ n.Coprime (M f χ)), ArithmeticFunction.vonMangoldt n :=
            priv_R2_unrestricted_pointwise gj hgj LL (M f χ) χ (Z f χ) (H f χ)
      _ ≤ ‖wuEm gj LL (M f χ) χ (Z f χ) (H f χ)‖ + D :=
            add_le_add le_rfl (hcount f hf χ hχ)
  -- the error is at most Q' x^theta / log x ^ (A + 6)
  have hD0 : 0 ≤ D := by positivity
  have hQLL : Q' * LL ≤ x ^ ((9 : ℝ) / 10) := by
    calc Q' * LL ≤ x ^ (θ - 1 / 2) * x ^ ((5 * θ - 3) / 2 - ε) :=
          mul_le_mul hQx hLLle (Nat.cast_nonneg _) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ ((θ - 1 / 2) + ((5 * θ - 3) / 2 - ε)) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ ((9 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hx1nat (by linarith)
  have hsplit10 : x ^ ((9 : ℝ) / 10) = x * x ^ (-(1 : ℝ) / 10) := by
    rw [← Real.rpow_one_add' hxpos.le (by norm_num)]; norm_num
  have hpos10 : 0 < x ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hxpos _
  have hinv10 : x ^ (-(1 : ℝ) / 10) = 1 / x ^ ((1 : ℝ) / 10) := by
    rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring, Real.rpow_neg hxpos.le]
    exact (one_div _).symm
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos _
  have hQ'x : Q' ≤ x ^ θ * x ^ (-(1 : ℝ) / 10) := by
    refine hQx.trans ?_
    rw [← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx1nat (by linarith)
  have hkey : Q' * (x ^ θ * LL / x + 1) ≤ 2 * x ^ θ * x ^ (-(1 : ℝ) / 10) := by
    have h1 : Q' * (x ^ θ * LL / x) ≤ x ^ θ * x ^ (-(1 : ℝ) / 10) := by
      rw [show Q' * (x ^ θ * LL / x) = x ^ θ * (Q' * LL) / x by ring]
      rw [div_le_iff₀ hxpos]
      calc x ^ θ * (Q' * LL) ≤ x ^ θ * x ^ ((9 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hQLL hxθ.le
        _ = x ^ θ * x ^ (-(1 : ℝ) / 10) * x := by rw [hsplit10]; ring
    nlinarith
  have hlog : Real.log x ^ (A + 1 + 8) ≤ 1 / (8 * C) * x ^ ((1 : ℝ) / 10) := by
    have := hx2 x hx2'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg hpos10.le] at this
    exact this
  have hpow : Real.log x ^ (A + 1 + 8) = Real.log x ^ 3 * Real.log x ^ (A + 6) := by
    rw [show A + 1 + 8 = ((3 : ℕ) : ℝ) + (A + 6) by push_cast; ring, Real.rpow_add hLpos,
      Real.rpow_natCast]
  have hP6 : 0 < Real.log x ^ (A + 6) := Real.rpow_pos_of_pos hLpos _
  have herr : ∑ f ∈ Blk, ((Prim f).card : ℝ) * D ≤ 1 * Q' * x ^ θ / log x ^ (A + 6) := by
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hpairs hD0).trans ?_
    rw [hD, one_mul, le_div_iff₀ hP6]
    have hQ0 : 0 ≤ Q' := by linarith
    calc 4 * Q' ^ 2 * (C * Real.log x ^ 3 * (x ^ θ * LL / x + 1)) * Real.log x ^ (A + 6)
        = 4 * C * Q' * (Q' * (x ^ θ * LL / x + 1)) *
            (Real.log x ^ 3 * Real.log x ^ (A + 6)) := by ring
      _ ≤ 4 * C * Q' * (2 * x ^ θ * x ^ (-(1 : ℝ) / 10)) *
            (1 / (8 * C) * x ^ ((1 : ℝ) / 10)) := by
          rw [← hpow]
          gcongr
      _ = Q' * x ^ θ * (x ^ (-(1 : ℝ) / 10) * x ^ ((1 : ℝ) / 10)) := by
          field_simp
          norm_num
      _ = Q' * x ^ θ := by
          rw [hinv10, one_div, inv_mul_cancel₀ hpos10.ne', mul_one]
  exact hsum.trans (by
    calc _ ≤ K0 * Q' * x ^ θ / log x ^ (A + 6) + 1 * Q' * x ^ θ / log x ^ (A + 6) :=
          add_le_add hblk herr
      _ = (K0 + 1) * Q' * x ^ θ / log x ^ (A + 6) := by ring)

open Classical in
/-- Wu 1993 page 119, relation 3.9: the exact statement of `leaf_wu_R2_block_case_one` from the
two LEAFs of this file. The l range is the disjoint union over j at most log_2 L of the ranges
2^j at most l below 2^(j+1), so |E'_m| is at most the sum over j of |E''_m|; there are at most
(1 + 1/log 2) log x values of j, as L is at most x. -/
theorem wu_R2_case_one_of_parts : type_of% leaf_wu_R2_block_case_one := by
  intro θ ε A hε hε1 hθ hθc hθ1 hA
  obtain ⟨B, hB, r, hr, K1, hK1, x1, H1⟩ :=
    leaf_wu_R2_case_one_dyadic_l θ ε A hε hε1 hθ hθc hθ1 hA
  obtain ⟨K2, hK2, x2, H2⟩ :=
    leaf_wu_R2_case_one_coprime_removal θ ε A hε hε1 hθ hθc hθ1 hA B hB
  set c : ℝ := 1 + 1 / Real.log 2 with hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < c := by positivity
  refine ⟨B, hB, r, hr, K2 + c * K1, by positivity, max (max x1 x2) (Real.exp 1), ?_⟩
  intro x hx g hg M H Z hMHZ Q' hFQ' hQQ
  have hx1' : x1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2' : x2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hQ'1 : 1 ≤ Q' := (Real.one_le_rpow hL1 hr.le).trans hFQ'
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  set J : ℕ := Nat.log 2 LL + 1 with hJ
  -- the n sum of E'_m and E''_m
  set Sn : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ l =>
    (g l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hSn
  have hrem := H2 x hx2' g hg M H Z hMHZ Q' hQ'1 hQQ
  -- |E'_m| is at most the sum over j < J of |E''_m|
  have hsplit : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
      ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)), Sn f χ l‖ ≤
        ∑ j ∈ range J, ‖∑ l ∈ (Icc 1 LL).filter
            (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ := by
    intro f χ
    have hmaps : ∀ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
        Nat.log 2 l ∈ range J := by
      intro l hl
      rw [Finset.mem_filter, Finset.mem_Icc] at hl
      rw [Finset.mem_range, hJ]
      have := Nat.log_mono_right (b := 2) hl.1.2
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.filter_filter]
  -- each j gives at most K1 Q' x^theta / log x ^ (A + 6)
  have hj : ∀ j ∈ range J,
      ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
            (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ ≤
        K1 * Q' * x ^ θ / log x ^ (A + 6) := by
    intro j _
    by_cases h2j : 2 ^ j ≤ LL
    · exact H1 x hx1' g hg M H Z hMHZ Q' hFQ' hQQ j h2j
    · rw [Finset.sum_eq_zero]
      · positivity
      · intro f _
        refine Finset.sum_eq_zero (fun χ _ => ?_)
        rw [Finset.sum_eq_zero, norm_zero]
        intro l hl
        exfalso
        rw [Finset.mem_filter, Finset.mem_Icc] at hl
        have hl0 : l ≠ 0 := by omega
        have := Nat.pow_log_le_self 2 hl0
        rw [hl.2.2] at this
        exact h2j (this.trans hl.1.2)
  -- J is at most c log x
  have hJle : (J : ℝ) ≤ c * Real.log x := by
    have hlog : (Nat.log 2 LL : ℝ) ≤ Real.log x / Real.log 2 := by
      rcases Nat.eq_zero_or_pos LL with h0 | hpos
      · rw [h0, Nat.log_zero_right]; simp only [Nat.cast_zero]; positivity
      · have hp : 2 ^ Nat.log 2 LL ≤ LL := Nat.pow_log_le_self 2 (by omega)
        have hLLx : (LL : ℝ) ≤ x := by
          refine (Nat.floor_le (Real.rpow_nonneg hxpos.le _)).trans ?_
          calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
            _ = x := Real.rpow_one x
        have h2 : ((2 : ℝ) ^ Nat.log 2 LL) ≤ x := by
          exact_mod_cast (show ((2 ^ Nat.log 2 LL : ℕ) : ℝ) ≤ x from
            (Nat.cast_le.mpr hp).trans hLLx)
        have := Real.log_le_log (by positivity) h2
        rw [Real.log_pow] at this
        rw [le_div_iff₀ hlog2]; exact this
    rw [hJ]; push_cast
    have : Real.log x / Real.log 2 = 1 / Real.log 2 * Real.log x := by ring
    rw [hc]; nlinarith
  have hP : 0 < Real.log x ^ (A + 5) := Real.rpow_pos_of_pos hLpos _
  have hpow : Real.log x ^ (A + 6) = Real.log x ^ (A + 5) * Real.log x := by
    rw [show A + 6 = (A + 5) + 1 by ring, Real.rpow_add hLpos, Real.rpow_one]
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hxpos.le _
  refine hrem.trans ?_
  have hmain : ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
        (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)), Sn f χ l‖ ≤
      c * K1 * Q' * x ^ θ / log x ^ (A + 5) := by
    calc _ ≤ ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ∑ j ∈ range J, ‖∑ l ∈ (Icc 1 LL).filter
            (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ :=
          Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ => hsplit f χ))
      _ = ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 LL).filter
            (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.sum_comm]
      _ ≤ ∑ j ∈ range J, K1 * Q' * x ^ θ / log x ^ (A + 6) := Finset.sum_le_sum hj
      _ = J * (K1 * Q' * x ^ θ / log x ^ (A + 6)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ c * Real.log x * (K1 * Q' * x ^ θ / log x ^ (A + 6)) :=
          mul_le_mul_of_nonneg_right hJle (by positivity)
      _ = c * K1 * Q' * x ^ θ / log x ^ (A + 5) := by
          rw [hpow]; field_simp
  have := add_le_add hmain (le_refl (K2 * Q' * x ^ θ / log x ^ (A + 5)))
  calc _ ≤ c * K1 * Q' * x ^ θ / log x ^ (A + 5) + K2 * Q' * x ^ θ / log x ^ (A + 5) := this
    _ = (K2 + c * K1) * Q' * x ^ θ / log x ^ (A + 5) := by ring

#print axioms leaf_wu_R2_block_case_one
#print axioms leaf_wu_R2_case_one_coprime_removal
#print axioms leaf_wu_R2_case_one_dyadic_l
#print axioms wu_R2_case_one_of_parts

end LeanLab.Cai2002
