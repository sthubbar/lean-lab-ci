/-
Split of the MEDIUM LEAF `leaf_wu_R2_removal_count`, Split118WuR2Removal.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 119, the count behind relation 3.5 in case I.
ROUTE BURST burst-20261211, session S1, KEEP GOING on target Cai2002, part p5 of
claude/Cai2002-S1-b1211.

* LEAF `leaf_wu_removal_l_count`, class EASY: for each n, the l at most L with z < l n at most
  z + h number at most 2 h L / x + 1.
* LEAF `leaf_wu_removal_prime_power_sum`, class EASY: the sum over n at most N with (n, m) > 1
  of Lambda(n) is at most omega(m) log (N + 1).
* PROVED `wu_removal_count_of_parts`: the exact statement of `leaf_wu_R2_removal_count`.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2Removal

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Wu 1993 page 119, relation 3.5, the l count: for x at least 2, L at most x,
x/2 < z and 0 at most h, and every n, the number of l in [1, L] with z < l n at most z + h is at
most 2 h L / x + 1. For n = 0 there is no such l; for n at least 1 the l lie in an interval of
length h / n, and such an l exists only if n > z / L, at least x / (2L), so h / n is at most
2 h L / x. Class EASY. -/
theorem leaf_wu_removal_l_count :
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
theorem leaf_wu_removal_prime_power_sum :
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

/-- The exact statement of `leaf_wu_R2_removal_count` from the two LEAFs: swap the sums over l
and n, bound the l count by 2 h L / x + 1, the n sum by omega(m) log (N + 1), with N + 1 at most
3x, omega(m) at most log x / log 2 since 2^omega(m) is at most m, and log x at least log 2. -/
theorem wu_removal_count_of_parts : type_of% leaf_wu_R2_removal_count := by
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
    fun n => leaf_wu_removal_l_count x hx L hLx z h hz1 hh0 n
  have hsum := leaf_wu_removal_prime_power_sum m N hm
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

#print axioms leaf_wu_removal_l_count
#print axioms leaf_wu_removal_prime_power_sum
#print axioms wu_removal_count_of_parts

end LeanLab.Cai2002
