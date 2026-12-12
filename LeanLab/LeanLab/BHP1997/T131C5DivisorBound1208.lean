/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Proof of the statement of the LEAF `T131DiscardedSplit1208.leaf_discarded_c5_divisor_bound`:
a discarded C5 sum of display 4.25 with the cutoffs of Lemma 28, over a region inside the
page 42 region, is at most the number of divisors of k. A nonzero term has n1 to n5 prime,
since the region forces every alpha i to be positive, and ordered, so by unique
factorization it is fixed by the divisor of k that is the product of n1 to n5.
This file does not import the split file, so that it can merge on its own; the statement is
the same, written with the same two notations.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131C5DivisorBound1208
open Classical
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral, as in T131DiscardedSplit1208. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, the cutoffs of Lemma 28, as in T131DiscardedSplit1208. -/
local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

/-- Unique factorization for ordered prime 5 tuples: two monotone tuples of primes with the
same product are equal. PROVED. -/
theorem sorted_primes_eq {f g : Fin 5 → ℕ} (hfm : Monotone f) (hgm : Monotone g)
    (hfp : ∀ i, (f i).Prime) (hgp : ∀ i, (g i).Prime) (h : ∏ i, f i = ∏ i, g i) : f = g := by
  have hf := Nat.primeFactorsList_unique (n := ∏ i, f i) (l := List.ofFn f)
    (by rw [List.prod_ofFn]) (fun p hp => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' f p).mp hp
      exact hfp i)
  have hg := Nat.primeFactorsList_unique (n := ∏ i, f i) (l := List.ofFn g)
    (by rw [List.prod_ofFn, h]) (fun p hp => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' g p).mp hp
      exact hgp i)
  have heq := List.Perm.eq_of_sortedLE hfm.sortedLE_ofFn hgm.sortedLE_ofFn (hf.trans hg.symm)
  exact List.ofFn_injective heq

/-- A term of a C5 sum over a region inside the page 42 region with nonzero psi product has
n1 to n5 prime and ordered. PROVED. -/
theorem c5_term_facts (D : (Fin 5 → ℝ) → Prop) (hD : ∀ α, D α → α ∈ Region42) (x : ℝ)
    (k : ℕ) (hk : k ≠ 0) (n : Fin 6 → ℕ) (hn : ∀ i, n i ∈ k.divisors)
    (hR : D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x))
    (hne : ∏ i, roughIndicator (n i) ⌈c5Cut n i⌉₊ ≠ 0) :
    (∀ j : Fin 5, (n j.castSucc).Prime) ∧ Monotone (fun j : Fin 5 => n j.castSucc) := by
  have hreg := hD _ hR
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg
  obtain ⟨h01, h12, h23, h34, h4s, hs, hlo, hhi⟩ := hreg
  set a : Fin 5 → ℝ := fun i => Real.log (n i.castSucc : ℝ) / Real.log x with ha
  have p0 : 0 < a 0 := by simp only [ha]; linarith
  have hpos : ∀ j : Fin 5, 0 < a j := by
    intro j
    match j with
    | 0 => exact p0
    | 1 => exact lt_of_lt_of_le p0 h01
    | 2 => exact lt_of_lt_of_le p0 (h01.trans h12)
    | 3 => exact lt_of_lt_of_le p0 (h01.trans (h12.trans h23))
    | 4 => exact lt_of_lt_of_le p0 (h01.trans (h12.trans (h23.trans h34)))
  have hn1 : ∀ i, 1 ≤ n i := fun i => Nat.pos_of_mem_divisors (hn i)
  have hlogn : ∀ i, 0 ≤ Real.log (n i : ℝ) := fun i =>
    Real.log_nonneg (by exact_mod_cast hn1 i)
  have hlogx : 0 < Real.log x := by
    by_contra hle
    push_neg at hle
    have h0 := hpos 0
    have : a 0 ≤ 0 := by
      simp only [ha]
      exact div_nonpos_of_nonneg_of_nonpos (hlogn _) hle
    linarith
  have hge2 : ∀ j : Fin 5, 2 ≤ n j.castSucc := by
    intro j
    by_contra hlt
    have h1 : n j.castSucc = 1 := by have := hn1 j.castSucc; omega
    have := hpos j
    simp only [ha, h1, Nat.cast_one, Real.log_one, zero_div] at this
    exact lt_irrefl 0 this
  have hprod := Finset.prod_ne_zero_iff.mp hne
  refine ⟨fun j => ?_, ?_⟩
  · have hj := hprod j.castSucc (Finset.mem_univ _)
    have hcut : (if j.castSucc = Fin.last 5 then ((n 4 : ℕ) : ℝ)
        else ((n j.castSucc : ℕ) : ℝ)) = ((n j.castSucc : ℕ) : ℝ) :=
      if_neg (Fin.castSucc_ne_last j)
    simp only [hcut, Nat.ceil_natCast] at hj
    unfold roughIndicator at hj
    have hor : n j.castSucc = 1 ∨ n j.castSucc ≤ (n j.castSucc).minFac := by
      by_contra hc
      exact hj (if_neg hc)
    have h2 := hge2 j
    rcases hor with h | h
    · omega
    · rw [Nat.prime_def_minFac]
      exact ⟨h2, le_antisymm (Nat.minFac_le (by omega)) h⟩
  · rw [Fin.monotone_iff_le_succ]
    intro i
    have hle : a i.castSucc ≤ a i.succ := by
      match i with
      | 0 => exact h01
      | 1 => exact h12
      | 2 => exact h23
      | 3 => exact h34
    simp only [ha] at hle
    have hl := (div_le_div_iff_of_pos_right hlogx).mp hle
    have hp0 : (0 : ℝ) < (n (Fin.castSucc i.castSucc) : ℝ) := by
      exact_mod_cast hn1 _
    have := (Real.log_le_log_iff hp0 (by exact_mod_cast hn1 _)).mp hl
    exact_mod_cast this

/-- P0069 page 42, the divisor bound for one discarded C5 sum. PROVED. Same statement as the
LEAF `T131DiscardedSplit1208.leaf_discarded_c5_divisor_bound`. -/
theorem c5_divisor_bound (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (x : ℝ) (k : ℕ) :
    |buchstabSum 5 D c5Cut x k| ≤ ((k.divisors.card : ℕ) : ℝ) := by
  unfold buchstabSum
  set S := (Fintype.piFinset fun _ : Fin (5 + 1) => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x)) with hS
  set P : (Fin (5 + 1) → ℕ) → ℝ := fun n => ∏ i, roughIndicator (n i) ⌈c5Cut n i⌉₊ with hP
  have hP01 : ∀ n, 0 ≤ P n ∧ P n ≤ 1 := by
    intro n
    refine ⟨Finset.prod_nonneg (fun i _ => (roughIndicator_mem _ _).1), ?_⟩
    exact Finset.prod_le_one₀ (fun i _ => (roughIndicator_mem _ _).1)
      (fun i _ => (roughIndicator_mem _ _).2)
  have h1 : |∑ n ∈ S, (-1 : ℝ) ^ 5 * P n| ≤ ∑ n ∈ S, P n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro n _
    rw [abs_mul, abs_of_nonneg (hP01 n).1]
    norm_num
  have h2 : ∑ n ∈ S, P n ≤ ((S.filter (fun n => P n ≠ 0)).card : ℝ) := by
    rw [← Finset.sum_filter_ne_zero]
    calc ∑ n ∈ S.filter (fun n => P n ≠ 0), P n
        ≤ ∑ _n ∈ S.filter (fun n => P n ≠ 0), (1 : ℝ) :=
          Finset.sum_le_sum (fun n _ => (hP01 n).2)
      _ = _ := by simp
  have h3 : (S.filter (fun n => P n ≠ 0)).card ≤ k.divisors.card := by
    by_cases hk : k = 0
    · have hSe : S.filter (fun n => P n ≠ 0) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro n hn
        have hn' := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
        have := Fintype.mem_piFinset.mp hn'.1 0
        rw [hk] at this
        simp at this
      rw [hSe]
      simp
    have hmem : ∀ n ∈ S.filter (fun n => P n ≠ 0),
        (∀ i, n i ∈ k.divisors) ∧ ∏ i, n i = k ∧
        (∀ j : Fin 5, (n j.castSucc).Prime) ∧ Monotone (fun j : Fin 5 => n j.castSucc) := by
      intro n hn
      have hn1 := Finset.mem_filter.mp hn
      have hn2 := Finset.mem_filter.mp hn1.1
      have hdiv := Fintype.mem_piFinset.mp hn2.1
      exact ⟨hdiv, hn2.2.1, c5_term_facts D hD x k hk n hdiv hn2.2.2 hn1.2⟩
    apply Finset.card_le_card_of_injOn (fun n => ∏ j : Fin 5, n j.castSucc)
    · intro n hn
      obtain ⟨_, hprod, _, _⟩ := hmem n hn
      rw [Finset.mem_coe, Nat.mem_divisors]
      refine ⟨?_, hk⟩
      rw [← hprod, Fin.prod_univ_castSucc]
      exact dvd_mul_right _ _
    · intro n hn m hm hnm
      obtain ⟨_, hpn, hprn, hmn⟩ := hmem n hn
      obtain ⟨_, hpm, hprm, hmm⟩ := hmem m hm
      have hfg := sorted_primes_eq hmn hmm hprn hprm hnm
      have hcs : ∀ j : Fin 5, n j.castSucc = m j.castSucc := fun j => congrFun hfg j
      have hlast : n (Fin.last 5) = m (Fin.last 5) := by
        rw [Fin.prod_univ_castSucc] at hpn hpm
        have hc : ∏ j : Fin 5, n j.castSucc = ∏ j : Fin 5, m j.castSucc := hnm
        rw [hc] at hpn
        have hne : ∏ j : Fin 5, m j.castSucc ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hpm
          exact hk hpm.symm
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) (hpn.trans hpm.symm)
      funext i
      refine Fin.lastCases ?_ (fun j => hcs j) i
      exact hlast
  have h3' : (((S.filter (fun n => P n ≠ 0)).card : ℕ) : ℝ) ≤
      ((k.divisors.card : ℕ) : ℝ) := by exact_mod_cast h3
  exact h1.trans (h2.trans h3')

end LeanLab.BHP1997.T131C5DivisorBound1208

#print axioms LeanLab.BHP1997.T131C5DivisorBound1208.sorted_primes_eq
#print axioms LeanLab.BHP1997.T131C5DivisorBound1208.c5_term_facts
#print axioms LeanLab.BHP1997.T131C5DivisorBound1208.c5_divisor_bound
