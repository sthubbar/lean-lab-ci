/-
Split of the MEDIUM LEAF `leaf_wu_R2_removal_count`, Split118WuR2Removal.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 119, the count behind relation 3.5 in case I.
ROUTE BURST burst-20261211, session S1, KEEP GOING on target Cai2002, part p5 of
claude/Cai2002-S1-b1211.

* PROVED `leaf_wu_removal_l_count`, formerly a LEAF of class EASY, proved in part p6: for each
  n, the l at most L with z < l n at most z + h number at most 2 h L / x + 1.
* PROVED `leaf_wu_removal_prime_power_sum`, formerly a LEAF of class EASY, proved in part p7:
  the sum over n at most N with (n, m) > 1 of Lambda(n) is at most omega(m) log (N + 1).
* PROVED `wu_removal_count_of_parts`: the exact statement of `leaf_wu_R2_removal_count`.
* PROVED `wu_R2_case_one_coprime_removal_closed`, part p8: the exact statement of
  `leaf_wu_R2_case_one_coprime_removal`, sorry free.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2Removal

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Proved here, formerly a LEAF: Wu 1993 page 119, relation 3.5, the l count: for x at least 2, L at most x,
x/2 < z and 0 at most h, and every n, the number of l in [1, L] with z < l n at most z + h is at
most 2 h L / x + 1. For n = 0 there is no such l; for n at least 1 the l lie in an interval of
length h / n, and such an l exists only if n > z / L, at least x / (2L), so h / n is at most
2 h L / x. Formerly class EASY. -/
theorem leaf_wu_removal_l_count :
    ∀ x : ℝ, 2 ≤ x → ∀ L : ℕ, (L : ℝ) ≤ x → ∀ z h : ℝ, x / 2 < z → 0 ≤ h → ∀ n : ℕ,
      (((Icc 1 L).filter (fun l =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℝ) ≤ 2 * h * L / x + 1 := by
  intro x hx L hLx z h hz hh n
  have hxpos : 0 < x := by linarith
  have hzpos : 0 < z := by linarith
  have hR : 0 ≤ 2 * h * L / x + 1 := by positivity
  set T := (Icc 1 L).filter (fun l =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hT
  rcases T.eq_empty_or_nonempty with he | ⟨l0, hl0⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]; exact hR
  rw [hT, Finset.mem_filter, Finset.mem_Icc] at hl0
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, mul_zero, Nat.cast_zero] at hl0; linarith [hl0.2.1]
    · exact h0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  -- x < 2 L n, so h / n is at most 2 h L / x
  have hxLn : x ≤ 2 * L * n := by
    have h1 : z < (l0 : ℝ) * n := by have := hl0.2.1; push_cast at this; exact this
    have h2 : (l0 : ℝ) ≤ L := by exact_mod_cast hl0.1.2
    nlinarith
  have hhn : h / n ≤ 2 * h * L / x := by
    rw [div_le_div_iff₀ hnpos hxpos]; nlinarith
  -- T lies in Icc a b
  set a : ℕ := ⌊z / n⌋₊ + 1 with ha
  set b : ℕ := ⌊(z + h) / n⌋₊ with hb
  have hsub : T ⊆ Icc a b := by
    intro l hl
    rw [hT, Finset.mem_filter] at hl
    have h1 : z < (l : ℝ) * n := by have := hl.2.1; push_cast at this; exact this
    have h2 : (l : ℝ) * n ≤ z + h := by have := hl.2.2; push_cast at this; exact this
    rw [Finset.mem_Icc]
    constructor
    · have : z / n < l := by rw [div_lt_iff₀ hnpos]; exact h1
      have := (Nat.floor_lt (div_nonneg hzpos.le hnpos.le)).mpr this
      omega
    · exact Nat.le_floor (by rw [le_div_iff₀ hnpos]; exact h2)
  have hab : a ≤ b + 1 := by
    have := hsub (by rw [hT, Finset.mem_filter, Finset.mem_Icc]; exact hl0)
    rw [Finset.mem_Icc] at this; omega
  have hcard : (T.card : ℝ) ≤ (b : ℝ) + 1 - a := by
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    have h' : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - a := by
      rw [Nat.cast_sub hab]; push_cast; ring
    rw [← h']; exact_mod_cast this
  have hbR : (b : ℝ) ≤ (z + h) / n := Nat.floor_le (div_nonneg (by linarith) hnpos.le)
  have haR : z / n < (a : ℝ) := by
    rw [ha]; push_cast; exact Nat.lt_floor_add_one _
  have : (b : ℝ) + 1 - a ≤ h / n + 1 := by
    have e : (z + h) / n = z / n + h / n := by ring
    linarith
  linarith

/-- Proved here, formerly a LEAF: Wu 1993 page 119, relation 3.5, the prime powers: for m at least 1 and every N, the sum
over n at most N with (n, m) > 1 of Lambda(n) is at most omega(m) log (N + 1). Lambda(n) > 0
with (n, m) > 1 means n = p^k with p | m, and every such n at most N divides
M = the product over p | m of p^(log_p N), so the sum is at most the sum of Lambda over the
divisors of M, log M, at most omega(m) log (N + 1). Formerly class EASY. -/
theorem leaf_wu_removal_prime_power_sum :
    ∀ m N : ℕ, 1 ≤ m →
      ∑ n ∈ (range (N + 1)).filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n ≤
        (m.primeFactors.card : ℝ) * Real.log (N + 1) := by
  intro m N hm
  set M : ℕ := ∏ p ∈ m.primeFactors, p ^ Nat.log p N with hM
  have hM0 : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  set S := (range (N + 1)).filter (fun n => ¬ n.Coprime m) with hS
  -- every n in S with Lambda(n) nonzero divides M
  have hdiv : S.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆ M.divisors := by
    intro n hn
    rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨⟨hnN, hcop⟩, hΛ⟩ := hn
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := hΛ
    have hpm : p ∣ m := by
      by_contra hnd
      exact hcop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd))
    have hpf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
    have hkN : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt (by omega)
    rw [Nat.mem_divisors]
    refine ⟨?_, hM0⟩
    exact (Nat.pow_dvd_pow p hkN).trans (Finset.dvd_prod_of_mem _ hpf)
  have h1 : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ Real.log M := by
    rw [← Finset.sum_filter_ne_zero, ← ArithmeticFunction.vonMangoldt_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hdiv
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h2 : Real.log M ≤ (m.primeFactors.card : ℝ) * Real.log (N + 1) := by
    rw [hM, Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).ne_zero
      exact_mod_cast pow_ne_zero _ this)]
    have hb : ∀ p ∈ m.primeFactors,
        Real.log (((p ^ Nat.log p N : ℕ) : ℝ)) ≤ Real.log ((N : ℝ) + 1) := by
      intro p hp
      have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
      have hle : p ^ Nat.log p N ≤ N + 1 := by
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · rw [h0, Nat.log_zero_right, pow_zero]
          omega
        · exact (Nat.pow_log_le_self p (by omega)).trans (by omega)
      exact Real.log_le_log (by exact_mod_cast pow_pos hp0 _) (by exact_mod_cast hle)
    calc ∑ p ∈ m.primeFactors, Real.log (((p ^ Nat.log p N : ℕ) : ℝ))
        ≤ ∑ p ∈ m.primeFactors, Real.log ((N : ℝ) + 1) := Finset.sum_le_sum hb
      _ = (m.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  exact h1.trans h2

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
      by_cases h1 : P l n <;> by_cases h2 : n.Coprime m <;> simp_all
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

open Classical in
/-- Part p8: the exact statement of `leaf_wu_R2_case_one_coprime_removal` of
Split118WuR2CaseOne.lean, sorry free, from `wu_R2_case_one_coprime_removal_of_count` and the
proved count `wu_removal_count_of_parts`. -/
theorem wu_R2_case_one_coprime_removal_closed :
    type_of% leaf_wu_R2_case_one_coprime_removal :=
  wu_R2_case_one_coprime_removal_of_count wu_removal_count_of_parts

#print axioms leaf_wu_removal_l_count
#print axioms leaf_wu_removal_prime_power_sum
#print axioms wu_removal_count_of_parts
#print axioms wu_R2_case_one_coprime_removal_closed

end LeanLab.Cai2002
