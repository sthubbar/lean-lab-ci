/-
Split of the dimension two weighted sieve bound `siebert` in Tao2012/Decomp1555a.lean.

The proof is cut into six steps: the empty tiny range below five, the finite middle
range from five to eight, the empty range of long shifts, nonnegativity of the right
side, the explicit-error dimension two Selberg upper bound for the large range, and
the elementary comparison of the logarithmic coefficient. The assembly
`siebert_split` is short and carries no `sorry`.
AI-written Lean code. Checked only by the Lean kernel.
-/
import LeanLab.Tao2012.Decomp1555a

namespace LeanLab.Tao2012.Decomp1555

open Real Finset MeasureTheory
open scoped ComplexConjugate
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius


private lemma siebert_twinConst_nonneg_k7q2 : 0 ≤ twinConst := by
  unfold twinConst
  apply mul_nonneg (by norm_num)
  apply tprod_nonneg
  intro p
  split_ifs with h2
  · have hp3n : 3 ≤ (p : ℕ) := by
      have := p.property.two_le
      omega
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3n
    have hden : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hle : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  · norm_num

private lemma siebert_prodFac_ge_one_k7q2 {k : ℕ} (hk : 0 < k) : 1 ≤ prodFac k := by
  unfold prodFac
  calc (1 : ℝ) = ∏ p ∈ k.primeFactors, (1 : ℝ) := by simp
    _ ≤ ∏ p ∈ k.primeFactors,
        (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      apply Finset.prod_le_prod₀
      · intro p hp; norm_num
      · intro p hp
        by_cases h : 2 < p
        · rw [if_pos h]
          have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h
          have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          exact (le_div_iff₀ hden).mpr (by linarith)
        · rw [if_neg h]

private lemma siebert_summable_u_k7q2 :
    Summable (fun n : ℕ => if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0) := by
  have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
  · split_ifs <;> first | exact le_rfl | exact div_nonneg (by norm_num) (sq_nonneg _)
  · split_ifs with h
    · exact le_rfl
    · exact div_nonneg (by norm_num) (sq_nonneg _)

private lemma siebert_multipliable_g_k7q2 :
    Multipliable (fun n : ℕ => if 2 ≤ n then (1 : ℝ) - 1 / (n : ℝ) ^ 2 else 1) := by
  have hu := siebert_summable_u_k7q2
  have h := Real.multipliable_one_add_of_summable
    (f := fun n : ℕ => -(if 2 ≤ n then (1 : ℝ) / (n : ℝ) ^ 2 else 0)) hu.neg
  refine h.congr fun n => ?_
  split_ifs <;> ring

private lemma siebert_gTelescope_k7q2 (N : ℕ) (hN : 2 ≤ N) :
    (∏ n ∈ Finset.range N, (if 2 ≤ n then (1 : ℝ) - 1 / (n : ℝ) ^ 2 else 1)) =
      (N : ℝ) / (2 * ((N : ℝ) - 1)) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Finset.prod_range_succ]
  | succ n hn ih =>
      rw [Finset.prod_range_succ, ih, if_pos hn]
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hn1 : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      push_cast
      field_simp [hn0, hn1]
      ring

private lemma siebert_tprod_g_ge_half_k7q2 :
    (1 / 2 : ℝ) ≤ ∏' n : ℕ, (if 2 ≤ n then (1 : ℝ) - 1 / (n : ℝ) ^ 2 else 1) := by
  have hmul := siebert_multipliable_g_k7q2
  apply ge_of_tendsto' hmul.hasProd.tendsto_prod_nat
  intro N
  by_cases hN : N < 2
  · interval_cases N <;> norm_num [Finset.prod_range_succ]
  · have hN2 : 2 ≤ N := le_of_not_gt hN
    rw [siebert_gTelescope_k7q2 N hN2]
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) < 2 * ((N : ℝ) - 1))]
    nlinarith

private lemma siebert_twinConst_ge_one_k7q2 : 1 ≤ twinConst := by
  classical
  let e : Nat.Primes → ℕ := fun p => if 2 < (p : ℕ) then (p : ℕ) - 1 else 0
  let G : ℕ → ℝ := fun n => if 2 ≤ n then (1 : ℝ) - 1 / (n : ℝ) ^ 2 else 1
  let F : Nat.Primes → ℝ := fun p =>
    if 2 < (p : ℕ) then (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have he_inj : Function.Injective e := by
    intro p q hpq
    apply Subtype.ext
    have hp2 := p.property.two_le
    have hq2 := q.property.two_le
    unfold e at hpq
    by_cases hp : 2 < (p : ℕ)
    · by_cases hq : 2 < (q : ℕ)
      · simp only [if_pos hp, if_pos hq] at hpq
        omega
      · simp only [if_pos hp, if_neg hq] at hpq
        omega
    · by_cases hq : 2 < (q : ℕ)
      · simp only [if_neg hp, if_pos hq] at hpq
        omega
      · have hp_eq : (p : ℕ) = 2 := by omega
        have hq_eq : (q : ℕ) = 2 := by omega
        omega
  have hprimes : (∏' p : Nat.Primes, F p) = ∏' n : Set.range e, G (n : ℕ) := by
    rw [tprod_range (g := e) (f := G) he_inj]
    apply tprod_congr
    intro p
    dsimp [F, G, e]
    by_cases hp : 2 < (p : ℕ)
    · have hp1 : 1 ≤ (p : ℕ) := by have := p.property.two_le; omega
      have hge2 : 2 ≤ (p : ℕ) - 1 := by have := p.property.two_le; omega
      have hcast : (((p : ℕ) - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub hp1, Nat.cast_one]
      simp [hp, hge2, hcast]
    · have hpeq : (p : ℕ) = 2 := by have := p.property.two_le; omega
      simp [hp, hpeq]
  have hg_mul : Multipliable G := siebert_multipliable_g_k7q2
  let u2 : ℕ → ℝ := fun n => if n ∈ Set.range e then (1 : ℝ) / (n : ℝ) ^ 2 else 0
  have hu2 : Summable u2 := by
    have hu := siebert_summable_u_k7q2
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hu
    · dsimp [u2]
      split_ifs <;> positivity
    · dsimp [u2]
      by_cases hn : n ∈ Set.range e
      · rw [if_pos hn]
        rcases hn with ⟨p, hpn⟩
        rw [← hpn]
        dsimp [e]
        by_cases hp : 2 < (p : ℕ)
        · have hpge : 2 ≤ (p : ℕ) - 1 := by have := p.property.two_le; omega
          simp [hp, hpge]
        · have hpeq : (p : ℕ) = 2 := by have := p.property.two_le; omega
          simp [hp, hpeq]
      · rw [if_neg hn]
        split_ifs <;> positivity
  have hgind_eq : (fun n : ℕ => 1 - u2 n) = Set.mulIndicator (Set.range e) G := by
    funext n
    dsimp [G, u2]
    by_cases hn : n ∈ Set.range e
    · rw [Set.mulIndicator_of_mem hn]
      have hn0or : n = 0 ∨ 2 ≤ n := by
        rcases hn with ⟨p, hpn⟩
        rw [← hpn]
        dsimp [e]
        by_cases hp : 2 < (p : ℕ)
        · rw [if_pos hp]
          right
          have := p.property.two_le; omega
        · rw [if_neg hp]
          left
          rfl
      rcases hn0or with rfl | hn2
      · simp [hn]
      · rw [if_pos hn, if_pos hn2]
    · rw [Set.mulIndicator_of_notMem hn, if_neg hn]; ring
  have hgind_mul : Multipliable (Set.mulIndicator (Set.range e) G) := by
    rw [← hgind_eq]
    have h := Real.multipliable_one_add_of_summable
      (f := fun n : ℕ => -u2 n) hu2.neg
    refine h.congr fun n => ?_
    ring
  have hG_nonneg : ∀ n, 0 ≤ G n := by
    intro n
    dsimp [G]
    by_cases hn : 2 ≤ n
    · rw [if_pos hn]
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
      have hle : 1 / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one hnpos]
        nlinarith
      linarith
    · rw [if_neg hn]; norm_num
  have hind_nonneg : ∀ n, 0 ≤ (Set.mulIndicator (Set.range e) G) n := by
    intro n
    by_cases hn : n ∈ Set.range e
    · rw [Set.mulIndicator_of_mem hn]; exact hG_nonneg n
    · rw [Set.mulIndicator_of_notMem hn]; norm_num
  have hle_ind : ∀ n, G n ≤ (Set.mulIndicator (Set.range e) G) n := by
    intro n
    by_cases hn : n ∈ Set.range e
    · rw [Set.mulIndicator_of_mem hn]
    · rw [Set.mulIndicator_of_notMem hn]
      dsimp [G]
      by_cases hn2 : 2 ≤ n
      · rw [if_pos hn2]
        have hle : 1 / (n : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
          nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
        have hnonneg : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
        linarith
      · rw [if_neg hn2]
  have hcomp : (∏' n : ℕ, G n) ≤ ∏' n : Set.range e, G (n : ℕ) := by
    have htG := hg_mul.hasProd.tendsto_prod_nat
    have htI := hgind_mul.hasProd.tendsto_prod_nat
    have hlim := le_of_tendsto_of_tendsto' htG htI (fun N => ?_)
    · have hind_eq : (∏' n : Set.range e, G (n : ℕ)) =
          ∏' n : ℕ, (Set.mulIndicator (Set.range e) G) n :=
        tprod_subtype (Set.range e) G
      exact hind_eq.symm ▸ hlim
    · apply Finset.prod_le_prod₀
      · intro n hn; exact hG_nonneg n
      · intro n hn; exact hle_ind n
  have hf_ge : (1 / 2 : ℝ) ≤ ∏' p : Nat.Primes, F p := by
    rw [hprimes]
    exact le_trans siebert_tprod_g_ge_half_k7q2 hcomp
  unfold twinConst
  calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
    _ ≤ 2 * (∏' p : Nat.Primes, F p) :=
        mul_le_mul_of_nonneg_left hf_ge (by norm_num)

/-- LEAF. Step one: the tiny range below five. For `1 < x < 5` and positive even `k`,
no prime `p` can have `p` and `p + k` both prime with `p + k <= x`: the only candidate
below five would give `p = 3`, `k = 2`, `p + k = 5 > x`, and `p = 2` never pairs with
positive even `k`. Hence the count is zero. -/
theorem siebert_count_small {x : ℝ} (hx : 1 < x) (h5 : x < 5) {k : ℕ} (hk : 0 < k)
    (hke : Even k) : twinCount x k = 0 := by
  unfold twinCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨hprange, hpp, hpos, hpkprime, hple⟩
  have hfl : ⌊x⌋₊ ≤ 4 := by
    have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hlt : (⌊x⌋₊ : ℝ) < 5 := lt_of_le_of_lt hle h5
    have hltN : ⌊x⌋₊ < 5 := by exact_mod_cast hlt
    omega
  have hp_le : p ≤ 4 := by omega
  have hp2 : 2 ≤ p := hpp.two_le
  have hk2 : 2 ≤ k := by
    have hdvd : 2 ∣ k := hke.two_dvd
    obtain ⟨m, hm⟩ := hdvd
    omega
  interval_cases p
  · have hcast : ((((2 : ℕ) : ℤ) + (k : ℤ))).natAbs = 2 + k := by
      have : (((2 : ℕ) : ℤ) + (k : ℤ)) = ((2 + k : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_natCast]
    rw [hcast] at hpkprime
    have heven : Even (2 + k) := by
      apply even_iff_two_dvd.mpr
      exact dvd_add (dvd_refl 2) hke.two_dvd
    have heq : 2 + k = 2 := (Nat.Prime.even_iff hpkprime).mp heven
    omega
  · have hge : (5 : ℤ) ≤ (3 : ℤ) + (k : ℤ) := by omega
    have hgeR : (5 : ℝ) ≤ (((3 : ℤ) + (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast hge
    norm_num at hgeR hple
    linarith
  · norm_num at hpp


private lemma siebert_mid_count_le_two_k7q2 {x : ℝ} (hx5 : 5 ≤ x) (hx8 : x < 8) {k : ℕ}
    (hk : 0 < k) (hke : Even k) : twinCount x k ≤ 2 := by
  unfold twinCount
  have hsub : ((Finset.range (⌊x⌋₊ + 1)).filter fun p : ℕ =>
      Nat.Prime p ∧ 0 < (p : ℤ) + (k : ℤ) ∧ ((p : ℤ) + (k : ℤ)).natAbs.Prime ∧
        (((p : ℤ) + (k : ℤ) : ℤ) : ℝ) ≤ x) ⊆ ({3, 5} : Finset ℕ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨hprange, hpp, hpos, hpkprime, hple⟩
    have hp_le : p ≤ 7 := by
      have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hltR : (⌊x⌋₊ : ℝ) < 8 := lt_of_le_of_lt hle hx8
      have hltN : ⌊x⌋₊ < 8 := by exact_mod_cast hltR
      omega
    have hp2 : 2 ≤ p := hpp.two_le
    have hk2 : 2 ≤ k := by
      have hdvd : 2 ∣ k := hke.two_dvd
      obtain ⟨m, hm⟩ := hdvd
      omega
    have hpne2 : p ≠ 2 := by
      intro hpe
      subst p
      have hcast : ((((2 : ℕ) : ℤ) + (k : ℤ))).natAbs = 2 + k := by
        have : (((2 : ℕ) : ℤ) + (k : ℤ)) = ((2 + k : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_natCast]
      rw [hcast] at hpkprime
      have heven : Even (2 + k) := by
        apply even_iff_two_dvd.mpr
        exact dvd_add (dvd_refl 2) hke.two_dvd
      have heq : 2 + k = 2 := (Nat.Prime.even_iff hpkprime).mp heven
      omega
    have hpne7 : p ≠ 7 := by
      intro hpe
      subst p
      have hge : (9 : ℤ) ≤ (7 : ℤ) + (k : ℤ) := by omega
      have hgeR : (9 : ℝ) ≤ (((7 : ℤ) + (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast hge
      norm_num at hgeR hple
      linarith
    simp only [Finset.mem_insert, Finset.mem_singleton]
    interval_cases p <;> first | omega | (norm_num at hpp)
  have hcard := Finset.card_le_card hsub
  simpa using hcard

/-- LEAF. Step two: the finite middle range `5 <= x < 8`. Here the floor of `x` is at
most seven, and direct inspection of the few possible prime pairs `(3, 5)`, `(5, 7)`,
`(3, 7)` gives at most two pairs, while the right side is at least `19` because the
logarithmic factor `x / log x ^ 2` is at least `1.84` on this interval and the
singular factor is at least one. -/
theorem siebert_mid_range {x : ℝ} (hx5 : 5 ≤ x) (hx8 : x < 8) {k : ℕ} (hk : 0 < k)
    (hke : Even k) :
    (twinCount x k : ℝ) ≤ 8 * twinConst * x / log x ^ 2 * prodFac k := by
  have hcount := siebert_mid_count_le_two_k7q2 hx5 hx8 hk hke
  have hcountR : (twinCount x k : ℝ) ≤ 2 := by exact_mod_cast hcount
  have htc : (1 : ℝ) ≤ twinConst := siebert_twinConst_ge_one_k7q2
  have hpf : (1 : ℝ) ≤ prodFac k := siebert_prodFac_ge_one_k7q2 hk
  have hxpos : (0 : ℝ) < x := by linarith
  have hlogpos : 0 < log x := Real.log_pos (by linarith)
  have hlog_le4 : log x ≤ 4 := by
    have hx2 : 0 < x / 2 := by linarith
    have h1 : log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos hx2
    have h2 : log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlogeq : log x = log (x / 2) + log 2 := by
      have hmul : (x / 2) * 2 = x := by ring
      calc log x = log ((x / 2) * 2) := by rw [hmul]
        _ = log (x / 2) + log 2 := by
              rw [Real.log_mul hx2.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hlog_sq_le : (log x) ^ 2 ≤ 16 := by nlinarith [hlog_le4, hlogpos]
  have hdenpos : (0 : ℝ) < (log x) ^ 2 := sq_pos_of_pos hlogpos
  have hxdiv : (5 / 16 : ℝ) ≤ x / (log x) ^ 2 := by
    rw [le_div_iff₀ hdenpos]
    nlinarith
  have htcx : (8 : ℝ) * 1 * (5 / 16) ≤ 8 * twinConst * (x / (log x) ^ 2) := by
    have h1 : (8 : ℝ) ≤ 8 * twinConst := by nlinarith
    have h2 : (0 : ℝ) ≤ 8 * twinConst := by linarith
    have h3 : (8 : ℝ) * (5 / 16) ≤ 8 * twinConst * (x / (log x) ^ 2) := by
      calc (8 : ℝ) * (5 / 16) = 8 * (5 / 16 : ℝ) := by ring
        _ ≤ 8 * twinConst * (5 / 16) := by nlinarith
        _ ≤ 8 * twinConst * (x / (log x) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hxdiv h2
    linarith
  have hrhs : (2 : ℝ) ≤ 8 * twinConst * x / log x ^ 2 * prodFac k := by
    have hrew : 8 * twinConst * x / log x ^ 2 * prodFac k =
        8 * twinConst * (x / (log x) ^ 2) * prodFac k := by ring
    rw [hrew]
    have hbase : (8 : ℝ) * 1 * (5 / 16) ≤
        8 * twinConst * (x / (log x) ^ 2) * prodFac k := by
      have hnonneg : (0 : ℝ) ≤ 8 * twinConst * (x / (log x) ^ 2) := by positivity
      calc (8 : ℝ) * 1 * (5 / 16) = 8 * (5 / 16 : ℝ) := by ring
        _ ≤ 8 * twinConst * (x / (log x) ^ 2) := by
            have := htcx
            linarith
        _ ≤ 8 * twinConst * (x / (log x) ^ 2) * prodFac k := by
            have := mul_le_mul_of_nonneg_left hpf hnonneg
            nlinarith
    linarith
  exact le_trans hcountR hrhs

/-- LEAF. Step three: the long shift case `x < k + 2`. A counted prime satisfies
`p >= 2`, so `p + k >= k + 2 > x`, which contradicts the requirement `p + k <= x`;
therefore the count is zero. -/
theorem siebert_shift_out {x : ℝ} (hx : 1 < x) {k : ℕ} (hshift : x < (k : ℝ) + 2) :
    twinCount x k = 0 := by
  unfold twinCount
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨hprange, hpp, hpos, hpkprime, hple⟩
  have hp2 : 2 ≤ p := hpp.two_le
  have hge : (k : ℤ) + 2 ≤ (p : ℤ) + (k : ℤ) := by omega
  have hgeR : ((k : ℝ) + 2) ≤ (((p : ℤ) + (k : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hge
  norm_num at hgeR hple ⊢
  linarith

/-- LEAF. Step four: nonnegativity of the right side for `x > 1` and `k > 0`. The twin
constant and the prime factor product are nonnegative and `x / log x ^ 2` is positive,
so the whole expression is nonnegative. -/
theorem siebert_rhs_nonneg {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) :
    0 ≤ 8 * twinConst * x / log x ^ 2 * prodFac k := by
  have htc : 0 ≤ twinConst := siebert_twinConst_nonneg_k7q2
  have hx0 : 0 ≤ x := by linarith
  have hfac : 0 ≤ prodFac k := le_trans (by norm_num) (siebert_prodFac_ge_one_k7q2 hk)
  have h1 : 0 ≤ 8 * twinConst * x := by positivity
  have h2 : 0 ≤ 8 * twinConst * x / log x ^ 2 := by
    exact div_nonneg h1 (sq_nonneg (log x))
  exact mul_nonneg h2 hfac

/-- LEAF. Step five: the dimension two Selberg upper bound sieve with an explicit
logarithmic error allowance. For `x >= 8`, positive even `k`, and `k + 2 <= x`, it
bounds the count by `(4 * twinConst + 10 * twinConst * log log x / log x)` times
`x / log x ^ 2` times the singular factor product. This is the analytic sieve estimate
with a generous error term, weaker than the sharp leading constant. -/
theorem siebert_selberg_main {x : ℝ} (hx8 : 8 ≤ x) {k : ℕ} (hk : 0 < k) (hke : Even k)
    (hkx : (k : ℝ) + 2 ≤ x) :
    (twinCount x k : ℝ) ≤
      (4 * twinConst + 10 * twinConst * log (log x) / log x) *
        x / log x ^ 2 * prodFac k := by
  sorry

/-- LEAF. Step six: comparison of the logarithmic coefficient. For `x >= 8`, the
ratio `log (log x) / log x` is at most `1 / e`, which is less than `2 / 5`, so the
explicit error term is at most `4 * twinConst` and the coefficient is at most eight
times the twin constant. -/
theorem siebert_coeff_le {x : ℝ} (hx8 : 8 ≤ x) :
    4 * twinConst + 10 * twinConst * log (log x) / log x ≤ 8 * twinConst := by
  have htc : 0 ≤ twinConst := siebert_twinConst_nonneg_k7q2
  have hx1 : 0 < x := by linarith
  have hl : 0 < log x := Real.log_pos (by linarith)
  have hkey : log (log x) / log x ≤ 1 / exp 1 := by
    have hpos : 0 < log x / exp 1 := div_pos hl (Real.exp_pos 1)
    have hle := Real.log_le_sub_one_of_pos hpos
    have hlogeq : log (log x / exp 1) = log (log x) - 1 := by
      rw [Real.log_div (ne_of_gt hl) (Real.exp_pos 1).ne', Real.log_exp]
    have hbound : log (log x) ≤ log x / exp 1 := by linarith
    calc log (log x) / log x ≤ (log x / exp 1) / log x :=
          div_le_div_of_nonneg_right hbound hl.le
      _ = 1 / exp 1 := by field_simp
  have he : (5 / 2 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : (1 : ℝ) / exp 1 ≤ 2 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hratio : log (log x) / log x ≤ 2 / 5 := hkey.trans hinv
  have hmul : 10 * twinConst * (log (log x) / log x) ≤ 10 * twinConst * (2 / 5) :=
    mul_le_mul_of_nonneg_left hratio (by positivity)
  have hrew : 10 * twinConst * log (log x) / log x =
      10 * twinConst * (log (log x) / log x) := by ring
  rw [hrew]
  linarith [show 10 * twinConst * (2 / 5) = 4 * twinConst by ring]

private lemma siebert_prodFac_nonneg (k : ℕ) : 0 ≤ prodFac k := by
  unfold prodFac
  apply Finset.prod_nonneg
  intro p hp
  split_ifs with h
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp3 : 3 ≤ p := by
      have h2 : 2 ≤ p := hp_prime.two_le
      omega
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hnum : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hden : (0 : ℝ) ≤ (p : ℝ) - 2 := by linarith
    exact div_nonneg hnum hden
  · norm_num

/-- Assembly. The target statement follows from the six leaves: split at `x < 5`,
then `x < 8`, then the long shift `k + 2 > x`; in the remaining large range use the
Selberg estimate and multiply its coefficient comparison by the nonnegative factor
`x / log x ^ 2 * prodFac k`. No `sorry` appears in this body. -/
theorem siebert_split {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) (hke : Even k) :
    (twinCount x k : ℝ) ≤ 8 * twinConst * x / log x ^ 2 * prodFac k := by
  by_cases h5 : x < 5
  · have hzero := siebert_count_small hx h5 hk hke
    rw [hzero]
    simpa using siebert_rhs_nonneg hx hk
  · have hx5 : 5 ≤ x := le_of_not_gt h5
    by_cases h8 : x < 8
    · exact siebert_mid_range hx5 h8 hk hke
    · have hx8 : 8 ≤ x := le_of_not_gt h8
      by_cases hkx : (k : ℝ) + 2 ≤ x
      · have hmain := siebert_selberg_main hx8 hk hke hkx
        have hcoeff := siebert_coeff_le hx8
        have hlog : 0 < log x := Real.log_pos (by linarith)
        have hfac : 0 ≤ x / log x ^ 2 * prodFac k := by
          apply mul_nonneg
          · exact div_nonneg (by linarith) (sq_nonneg (log x))
          · exact siebert_prodFac_nonneg k
        have hmul := mul_le_mul_of_nonneg_right hcoeff hfac
        calc
          (twinCount x k : ℝ) ≤
              (4 * twinConst + 10 * twinConst * log (log x) / log x) *
                x / log x ^ 2 * prodFac k := hmain
          _ = (4 * twinConst + 10 * twinConst * log (log x) / log x) *
                (x / log x ^ 2 * prodFac k) := by ring
          _ ≤ (8 * twinConst) * (x / log x ^ 2 * prodFac k) := hmul
          _ = 8 * twinConst * x / log x ^ 2 * prodFac k := by ring
      · have hxlt : x < (k : ℝ) + 2 := lt_of_not_ge hkx
        have hzero := siebert_shift_out hx hxlt
        rw [hzero]
        simpa using siebert_rhs_nonneg hx hk

end LeanLab.Tao2012.Decomp1555
