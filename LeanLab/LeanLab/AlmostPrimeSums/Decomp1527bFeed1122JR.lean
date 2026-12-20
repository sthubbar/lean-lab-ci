/-
P0002 J.-R. Chen 1973, unit U-1527 file b, burst-20261122 feed1122 split of the two deep
main-term leaves `Decomp1527b.jr_mainSum_upper` and `Decomp1527b.jr_mainSum_lower`.

The split follows the proof of the linear sieve main term in Iwaniec-Kowalski, Section 6.4
equations (6.6)-(6.8) and Theorem 11.13, and Friedlander-Iwaniec, Opera de Cribro,
Section 6.3 and Chapter 11: the Rosser sum `Σ_{d∣P} λ^±_d g(d)` equals `V(z)` minus the
Buchstab tail `Σ_{e ∈ B^±} μ(e) g(e) V(p(e))`, where `B^±` is the set of first failures of the
Rosser cut-off and `p(e)` is the least prime factor of `e`; the sign of `μ(e)` on `B^±` is fixed
by the parity of the failing index; the analytic heart is the bound of the tail by
`V(z)(F(s) - 1 + O((log D)^{-1/3}))`, respectively `V(z)(1 - f(s) + O((log D)^{-1/3}))`.

This file imports `Decomp1527b`, which defines `rosserWeight` and `LinearDensity`, so the
original file cannot import it back; the parents are proved here as `jr_mainSum_upper_of_leaves`
and `jr_mainSum_lower_of_leaves`, with exactly the statements of the parents.

AI-written Lean code, Claude, 2026-11-22. Binary Goldbach is OPEN; nothing here is progress on it.
-/
import LeanLab.AlmostPrimeSums.Decomp1527b

namespace LeanLab.AlmostPrimeSums.Decomp1527bFeed1122JR
open Finset Real ArithmeticFunction BoundingSieve LeanLab.AlmostPrimeSums.Decomp1527a
open LeanLab.AlmostPrimeSums.Decomp1527b
attribute [local instance] Classical.propDecidable

/-! ## Private combinatorial helpers for the Buchstab decomposition -/

private theorem decPrimes_eq_self (l : List ℕ) (hnd : l.Nodup)
    (hs : l.Pairwise (· ≥ ·)) (hp : ∀ p ∈ l, p.Prime) : decPrimes l.prod = l := by
  unfold decPrimes
  have hprod : (∏ p ∈ l.toFinset, p) = l.prod := by
    rw [List.prod_toFinset _ hnd]
    simp
  rw [← hprod, Nat.primeFactors_prod (fun p hp' => hp p (by simpa using hp'))]
  exact (List.toFinset_sort (r := (· ≥ ·)) hnd).mpr hs

private theorem squarefree_list_prod (l : List ℕ) (hnd : l.Nodup) (hp : ∀ p ∈ l, p.Prime) :
    Squarefree l.prod := by
  have hprod : (∏ p ∈ l.toFinset, p) = l.prod := by
    rw [List.prod_toFinset _ hnd]
    simp
  rw [← hprod]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun a ha b hb hab => ?_) (fun a ha => ?_)
  · show IsRelPrime a b
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hp a (by simpa using ha)) (hp b (by simpa using hb))).mpr hab
  · exact (hp a (by simpa using ha)).squarefree

private theorem decPrimes_prod_take (l : List ℕ) (hnd : l.Nodup)
    (hs : l.Pairwise (· ≥ ·)) (hp : ∀ p ∈ l, p.Prime) (k : ℕ) :
    decPrimes (l.take k).prod = l.take k :=
  decPrimes_eq_self _ (hnd.take (i := k)) (hs.take (i := k))
    (fun p hp' => hp p (List.mem_of_mem_take hp'))

private theorem mem_decPrimes_iff {d p : ℕ} : p ∈ decPrimes d ↔ p ∈ d.primeFactors :=
  Finset.mem_sort (r := (· ≥ ·))

private theorem prime_of_mem_decPrimes {d p : ℕ} (h : p ∈ decPrimes d) : p.Prime :=
  Nat.prime_of_mem_primeFactors ((mem_decPrimes_iff).mp h)

private theorem dvd_of_mem_decPrimes {d p : ℕ} (h : p ∈ decPrimes d) : p ∣ d :=
  Nat.dvd_of_mem_primeFactors ((mem_decPrimes_iff).mp h)

private theorem prod_decPrimes (d : ℕ) (hd : Squarefree d) : (decPrimes d).prod = d :=
  (Finset.sort_perm_toList _ _).prod_eq.trans
    ((Finset.prod_toList _).trans (Nat.prod_primeFactors_of_squarefree hd))

private theorem nodup_decPrimes (d : ℕ) : (decPrimes d).Nodup := Finset.sort_nodup _ _

private theorem pairwise_decPrimes (d : ℕ) : (decPrimes d).Pairwise (· ≥ ·) :=
  Finset.pairwise_sort _ _

private theorem prime_decPrimes (d : ℕ) : ∀ p ∈ decPrimes d, p.Prime :=
  fun p hp => prime_of_mem_decPrimes hp

private theorem decPrimes_prod_decPrimes_take (d : ℕ) (hd : Squarefree d) (k : ℕ) :
    decPrimes ((decPrimes d).take k).prod = (decPrimes d).take k :=
  decPrimes_prod_take _ (nodup_decPrimes d) (pairwise_decPrimes d) (prime_decPrimes d) k

private theorem squarefree_take_prod (d : ℕ) (k : ℕ) : Squarefree ((decPrimes d).take k).prod :=
  squarefree_list_prod _ (nodup_decPrimes d |>.take) (fun p hp => prime_of_mem_decPrimes (List.mem_of_mem_take hp))

private theorem decPrimes_one : decPrimes 1 = [] := by
  unfold decPrimes
  simp

private theorem decPrimes_prime {p : ℕ} (hp : p.Prime) : decPrimes p = [p] := by
  unfold decPrimes
  rw [hp.primeFactors, Finset.sort_singleton]

/-- Concatenation of the factor lists of squarefree numbers whose primes are separated. -/
private theorem decPrimes_mul_of_lt (a b : ℕ) (ha : Squarefree a) (hb : Squarefree b)
    (hlt : ∀ x ∈ decPrimes b, ∀ y ∈ decPrimes a, x < y) :
    decPrimes (a * b) = decPrimes a ++ decPrimes b := by
  have hprod : (decPrimes a ++ decPrimes b).prod = a * b := by
    rw [List.prod_append, prod_decPrimes a ha, prod_decPrimes b hb]
  rw [← hprod]
  refine decPrimes_eq_self _ ?_ ?_ ?_
  · rw [List.nodup_append]
    refine ⟨nodup_decPrimes a, nodup_decPrimes b, ?_⟩
    intro x hx y hy hxy
    subst hxy
    exact absurd (hlt x hy x hx) (lt_irrefl x)
  · rw [List.pairwise_append]
    exact ⟨pairwise_decPrimes a, pairwise_decPrimes b,
      fun x hx y hy => (hlt y hy x hx).le⟩
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact prime_of_mem_decPrimes h
    · exact prime_of_mem_decPrimes h

/-- The factor list of `e / e.minFac` is the factor list of `e` with its last entry removed. -/
private theorem decPrimes_div_minFac {e : ℕ} (he : Squarefree e) (h1 : e ≠ 1) :
    decPrimes (e / e.minFac) = (decPrimes e).dropLast := by
  have hp : e.minFac.Prime := Nat.minFac_prime h1
  have hdvd : e.minFac ∣ e := Nat.minFac_dvd e
  have hdvd' : e / e.minFac ∣ e := Nat.div_dvd_of_dvd hdvd
  have hsq : Squarefree (e / e.minFac) := he.squarefree_of_dvd hdvd'
  have hnot : ¬ e.minFac ∣ (e / e.minFac) := by
    intro hh
    have h2 : e.minFac * e.minFac ∣ e := by
      have h3 := Nat.mul_dvd_mul_right hh e.minFac
      simpa only [Nat.div_mul_cancel hdvd] using h3
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (he _ h2))
  have hlt : ∀ x ∈ decPrimes e.minFac, ∀ y ∈ decPrimes (e / e.minFac), x < y := by
    intro x hx y hy
    have hxp : x = e.minFac := by
      have hh := decPrimes_prime hp
      rw [hh] at hx
      simpa using hx
    subst hxp
    have hyp : y.Prime := prime_of_mem_decPrimes hy
    have hyle : e.minFac ≤ y :=
      Nat.minFac_le_of_dvd hyp.two_le ((dvd_of_mem_decPrimes (d := e / e.minFac) hy).trans hdvd')
    rcases hyle.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ dvd_of_mem_decPrimes (d := e / e.minFac) hy) hnot
  have hmul := decPrimes_mul_of_lt (e / e.minFac) e.minFac hsq hp.squarefree hlt
  rw [decPrimes_prime hp, Nat.div_mul_cancel hdvd] at hmul
  rw [hmul]
  simp



private theorem pairwise_getElem_le_of_le {l : List ℕ} (hs : l.Pairwise (· ≥ ·)) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) : l[j] ≤ l[i] := by
  rcases hij.lt_or_eq with h | h
  · exact List.pairwise_iff_getElem.mp hs i j hi hj h
  · cases h
    exact le_rfl

/-- The least prime factor of a prefix product is the last entry of the prefix. -/
private theorem minFac_prod_take (l : List ℕ) (hnd : l.Nodup) (hp : ∀ p ∈ l, p.Prime)
    (hs : l.Pairwise (· ≥ ·)) {m : ℕ} (hm : m < l.length) :
    (l.take (m + 1)).prod.minFac = l.getD m 0 := by
  have hme : m + 1 ≤ l.length := hm
  have hlen : (l.take (m + 1)).length = m + 1 := by
    rw [List.length_take, Nat.min_eq_left hme]
  have hm_len : m < (l.take (m + 1)).length := by omega
  have hprodT : (∏ p ∈ (l.take (m + 1)).toFinset, p) = (l.take (m + 1)).prod := by
    rw [List.prod_toFinset _ (hnd.take (i := m + 1))]
    simp
  have hpf : ((l.take (m + 1)).prod).primeFactors = (l.take (m + 1)).toFinset := by
    rw [← hprodT]
    exact Nat.primeFactors_prod (fun p hp' => hp p (List.mem_of_mem_take (List.mem_toFinset.mp hp')))
  have hmem : l[m] ∈ l.take (m + 1) := by
    have h1 : (l.take (m + 1))[m] ∈ l.take (m + 1) := List.getElem_mem hm_len
    rwa [List.getElem_take] at h1
  have hpm : (l[m]).Prime := hp _ (List.getElem_mem hm)
  have hdvd : l[m] ∣ (l.take (m + 1)).prod :=
    Nat.dvd_of_mem_primeFactors (by
      rw [hpf]
      exact (List.mem_toFinset (l := l.take (m + 1))).mpr hmem)
  have hle : (l.take (m + 1)).prod.minFac ≤ l[m] := Nat.minFac_le_of_dvd hpm.two_le hdvd
  have hne0 : (l.take (m + 1)).prod ≠ 0 :=
    (List.prod_pos (fun p hp' => (hp p (List.mem_of_mem_take hp')).pos)).ne'
  have hne1 : (l.take (m + 1)).prod ≠ 1 := by
    intro hh
    rw [hh] at hdvd
    have h2le := hpm.two_le
    have hle1 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hmin_mem : (l.take (m + 1)).prod.minFac ∈ ((l.take (m + 1)).prod).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd _, hne0⟩
  rw [hpf] at hmin_mem
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp
    ((List.mem_toFinset (l := l.take (m + 1))).mp hmin_mem)
  have hi' : i < l.length := by
    rw [hlen] at hi
    omega
  have hie' : l[i] = (l.take (m + 1)).prod.minFac := by
    rw [← hie, List.getElem_take]
  have hmi : i ≤ m := by
    rw [hlen] at hi
    omega
  have h2 : l[m] ≤ l[i] := pairwise_getElem_le_of_le hs hi' hm hmi
  rw [hie'] at h2
  have h3 : l[m] = (l.take (m + 1)).prod.minFac := le_antisymm h2 hle
  rw [← h3, List.getD_eq_getElem _ 0 hm]

private theorem getD_take_of_lt {l : List ℕ} {k m : ℕ} (hm : m < k) :
    (l.take k).getD m 0 = l.getD m 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hm]

/-- The cutoff conditions restrict to a prefix. -/
private theorem cond_take {D : ℝ} {b : Bool} {l : List ℕ} {k : ℕ}
    (h : ∀ m < l.length, (b = true ↔ m % 2 = 0) →
        ((l.take m).prod : ℝ) * ((l.getD m 0 : ℕ) : ℝ) ^ 3 < D) :
    ∀ m < (l.take k).length, (b = true ↔ m % 2 = 0) →
        (((l.take k).take m).prod : ℝ) * (((l.take k).getD m 0 : ℕ) : ℝ) ^ 3 < D := by
  intro m hm hb
  have hmk : m < k := by
    rw [List.length_take] at hm
    omega
  have hml : m < l.length := by
    rw [List.length_take] at hm
    omega
  have htake : (l.take k).take m = l.take m := by
    rw [List.take_take, Nat.min_eq_left hmk.le]
  rw [htake, getD_take_of_lt hmk]
  exact h m hml hb

private theorem cond_left_of_append {D : ℝ} {b : Bool} {la lb : List ℕ}
    (h : ∀ m < (la ++ lb).length, (b = true ↔ m % 2 = 0) →
        (((la ++ lb).take m).prod : ℝ) * (((la ++ lb).getD m 0 : ℕ) : ℝ) ^ 3 < D) :
    ∀ m < la.length, (b = true ↔ m % 2 = 0) →
        ((la.take m).prod : ℝ) * ((la.getD m 0 : ℕ) : ℝ) ^ 3 < D := by
  intro m hm hb
  have h1 := h m (by rw [List.length_append]; omega) hb
  rwa [List.take_append_of_le_length hm.le, List.getD_append _ _ _ _ hm] at h1



/-- The cutoff condition at an index inside the first block is the same for a concatenation. -/
private theorem cond_at_append_iff {D : ℝ} {la lb : List ℕ} (j : ℕ) (hj : j < la.length) :
    ((((la ++ lb).take j).prod : ℝ) * (((la ++ lb).getD j 0 : ℕ) : ℝ) ^ 3 < D)
      ↔ ((la.take j).prod : ℝ) * ((la.getD j 0 : ℕ) : ℝ) ^ 3 < D := by
  rw [List.take_append_of_le_length hj.le, List.getD_append _ _ _ _ hj]

/-- The Rosser weight of a prefix whose last cutoff fails is zero. -/
private theorem weight_prefix_eq_zero {D : ℝ} {b : Bool} {l : List ℕ}
    (hnd : l.Nodup) (hpr : ∀ p ∈ l, p.Prime) (hs : l.Pairwise (· ≥ ·))
    {k : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l.length)
    (hpar : (b = true ↔ (k - 1) % 2 = 0))
    (hviol : ¬ (((l.take (k - 1)).prod : ℝ) * ((l.getD (k - 1) 0 : ℕ) : ℝ) ^ 3 < D)) :
    rosserWeight D b ((l.take k).prod) = 0 := by
  unfold rosserWeight
  rw [if_neg ?_]
  rintro ⟨-, hc⟩
  rw [decPrimes_prod_take l hnd hs hpr k] at hc
  have hk1 : k - 1 < (l.take k).length := by
    rw [List.length_take]
    omega
  have hkey := hc (k - 1) hk1 hpar
  rw [List.take_take, Nat.min_eq_left (by omega : k - 1 ≤ k),
    getD_take_of_lt (by omega : k - 1 < k)] at hkey
  exact hviol hkey

/-- The prefix one step shorter has nonzero Rosser weight when every earlier cutoff holds. -/
private theorem weight_prefix_div_ne_zero {D : ℝ} {b : Bool} {l : List ℕ}
    (hnd : l.Nodup) (hpr : ∀ p ∈ l, p.Prime) (hs : l.Pairwise (· ≥ ·))
    {k : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l.length)
    (hmin : ∀ j < k - 1, (b = true ↔ j % 2 = 0) →
        ((l.take j).prod : ℝ) * ((l.getD j 0 : ℕ) : ℝ) ^ 3 < D) :
    rosserWeight D b ((l.take k).prod / (l.take k).prod.minFac) ≠ 0 := by
  have hk1 : k - 1 < l.length := by omega
  have hminfac : (l.take k).prod.minFac = l.getD (k - 1) 0 := by
    have hh := minFac_prod_take l hnd hpr hs (m := k - 1) hk1
    rwa [show k - 1 + 1 = k by omega] at hh
  have hprod : (l.take k).prod = (l.take (k - 1)).prod * l.getD (k - 1) 0 := by
    have hh := List.prod_take_succ l (k - 1) hk1
    rw [show k - 1 + 1 = k by omega] at hh
    rw [hh, List.getD_eq_getElem _ 0 hk1]
  have hpos : 0 < l.getD (k - 1) 0 := by
    have hh : l.getD (k - 1) 0 = l[k - 1] := List.getD_eq_getElem _ 0 hk1
    rw [hh]
    exact (hpr _ (List.getElem_mem hk1)).pos
  have hdiv : (l.take k).prod / (l.take k).prod.minFac = (l.take (k - 1)).prod := by
    rw [hminfac, hprod, Nat.mul_div_cancel _ hpos]
  rw [hdiv]
  have hsq : Squarefree ((l.take (k - 1)).prod) :=
    squarefree_list_prod (l.take (k - 1)) (hnd.take (i := k - 1))
      (fun p hp => hpr p (List.mem_of_mem_take hp))
  have hcond : ∀ j < (decPrimes ((l.take (k - 1)).prod)).length,
      (b = true ↔ j % 2 = 0) →
      (((decPrimes ((l.take (k - 1)).prod)).take j).prod : ℝ) *
        (((decPrimes ((l.take (k - 1)).prod)).getD j 0 : ℕ) : ℝ) ^ 3 < D := by
    intro j hj hb
    rw [decPrimes_prod_take l hnd hs hpr (k - 1)] at hj ⊢
    have hj' : j < k - 1 := by
      rw [List.length_take] at hj
      exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
    rw [List.take_take, Nat.min_eq_left hj'.le, getD_take_of_lt hj']
    exact hmin j hj' hb
  have hw : rosserWeight D b ((l.take (k - 1)).prod) = (moebius ((l.take (k - 1)).prod) : ℝ) := by
    unfold rosserWeight
    rw [if_pos ⟨hsq, hcond⟩]
  rw [hw]
  have hmu : ArithmeticFunction.moebius ((l.take (k - 1)).prod) ≠ 0 :=
    ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq
  exact_mod_cast hmu

/-- Existence and minimality of the first failing cutoff index. -/
private theorem exists_first_failure {D : ℝ} {b : Bool} {l : List ℕ}
    (h : ¬ ∀ m < l.length, (b = true ↔ m % 2 = 0) →
        ((l.take m).prod : ℝ) * ((l.getD m 0 : ℕ) : ℝ) ^ 3 < D) :
    ∃ m, m < l.length ∧ (b = true ↔ m % 2 = 0) ∧
      ¬ (((l.take m).prod : ℝ) * ((l.getD m 0 : ℕ) : ℝ) ^ 3 < D) ∧
      ∀ j < m, (b = true ↔ j % 2 = 0) →
        ((l.take j).prod : ℝ) * ((l.getD j 0 : ℕ) : ℝ) ^ 3 < D := by
  have hex : ∃ m, m < l.length ∧ (b = true ↔ m % 2 = 0) ∧
      ¬ (((l.take m).prod : ℝ) * ((l.getD m 0 : ℕ) : ℝ) ^ 3 < D) := by
    by_contra hc
    apply h
    intro m hm hb
    by_contra hv
    exact hc ⟨m, hm, hb, hv⟩
  have hspec := Nat.find_spec hex
  refine ⟨Nat.find hex, hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  intro j hj hb
  by_contra hv
  have h1 : Nat.find hex ≤ j := Nat.find_min' hex ⟨lt_trans hj hspec.1, hb, hv⟩
  omega



/-- Every prime factor of a divisor of the product of the primes below a bound is below it. -/
private theorem primeFactor_lt_of_dvd_prod_filter {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {f y : ℕ}
    (hy : y ∈ f.primeFactors) (hf : f ∣ ∏ q ∈ S, q) : y ∈ S := by
  have hyprime := Nat.prime_of_mem_primeFactors hy
  have hdvd : y ∣ ∏ q ∈ S, q := (Nat.dvd_of_mem_primeFactors hy).trans hf
  have hprod0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hS q hq).ne_zero)
  have := Nat.mem_primeFactors.mpr ⟨hyprime, hdvd, hprod0⟩
  rwa [Nat.primeFactors_prod hS] at this

/-- A first-failure prefix, multiplied by anything below its least prime, still fails. -/
private theorem not_cond_mul {D : ℝ} {b : Bool} {e f : ℕ}
    (hsqE : Squarefree e) (hne1 : e ≠ 1) (hsqF : Squarefree f)
    (hsep : ∀ x ∈ decPrimes f, ∀ y ∈ decPrimes e, x < y)
    (hcond1 : ∀ j < (decPrimes (e / e.minFac)).length, (b = true ↔ j % 2 = 0) →
        (((decPrimes (e / e.minFac)).take j).prod : ℝ) *
          (((decPrimes (e / e.minFac)).getD j 0 : ℕ) : ℝ) ^ 3 < D)
    (hnot : ¬ ∀ m < (decPrimes e).length, (b = true ↔ m % 2 = 0) →
        (((decPrimes e).take m).prod : ℝ) * (((decPrimes e).getD m 0 : ℕ) : ℝ) ^ 3 < D) :
    ¬ ∀ m < (decPrimes (e * f)).length, (b = true ↔ m % 2 = 0) →
        (((decPrimes (e * f)).take m).prod : ℝ) * (((decPrimes (e * f)).getD m 0 : ℕ) : ℝ) ^ 3 < D := by
  set le := decPrimes e with hle
  set k := le.length with hkdef
  have hle_nil : le ≠ [] := by
    intro h
    apply hne1
    rw [← prod_decPrimes e hsqE, ← hle, h]
    simp
  have hk1 : 1 ≤ k := by
    rw [hkdef]
    cases h : le with
    | nil => exact absurd h hle_nil
    | cons x xs => simp
  have hdec1 : decPrimes (e / e.minFac) = le.take (k - 1) := by
    rw [hle, decPrimes_div_minFac hsqE hne1, List.dropLast_eq_take, hkdef]
  have hcond1' : ∀ j < (le.take (k - 1)).length, (b = true ↔ j % 2 = 0) →
      (((le.take (k - 1)).take j).prod : ℝ) * (((le.take (k - 1)).getD j 0 : ℕ) : ℝ) ^ 3 < D := by
    intro j hj hb
    have h1 := hcond1 j (by rwa [hdec1]) hb
    rwa [hdec1] at h1
  have hpass : ∀ j < k - 1, (b = true ↔ j % 2 = 0) →
      ((le.take j).prod : ℝ) * ((le.getD j 0 : ℕ) : ℝ) ^ 3 < D := by
    intro j hj hb
    have h1 := hcond1' j (by rw [List.length_take]; omega) hb
    rwa [List.take_take, Nat.min_eq_left (by omega : j ≤ k - 1),
      getD_take_of_lt (by omega : j < k - 1)] at h1
  obtain ⟨m, hm, hpar, hviol⟩ : ∃ m, m < k ∧ (b = true ↔ m % 2 = 0) ∧
      ¬ (((le.take m).prod : ℝ) * ((le.getD m 0 : ℕ) : ℝ) ^ 3 < D) := by
    by_contra hc
    apply hnot
    intro m hm hb
    by_contra hv
    exact hc ⟨m, by rwa [hkdef], hb, hv⟩
  have hmk : m = k - 1 := by
    rcases lt_or_eq_of_le (show m ≤ k - 1 by omega) with h | h
    · exact absurd (hpass m h hpar) hviol
    · exact h
  subst hmk
  have hmul : decPrimes (e * f) = le ++ decPrimes f := by
    rw [hle]
    exact decPrimes_mul_of_lt e f hsqE hsqF hsep
  rw [hmul]
  intro hc
  have hkey := hc (k - 1) (by rw [List.length_append]; omega) hpar
  rw [cond_at_append_iff (k - 1) (by rw [hkdef]; omega)] at hkey
  exact hviol hkey



/-- A nonzero Rosser weight exhibits the squarefree cutoff conditions. -/
private theorem cond_of_weight_ne_zero {D : ℝ} {b : Bool} {x : ℕ} (hx : rosserWeight D b x ≠ 0) :
    Squarefree x ∧ ∀ m < (decPrimes x).length, (b = true ↔ m % 2 = 0) →
      (((decPrimes x).take m).prod : ℝ) * (((decPrimes x).getD m 0 : ℕ) : ℝ) ^ 3 < D := by
  by_contra hc
  apply hx
  unfold rosserWeight
  rw [if_neg]
  exact hc

/-- A vanishing Rosser weight of a squarefree number violates a cutoff condition. -/
private theorem not_cond_of_weight_eq_zero {D : ℝ} {b : Bool} {x : ℕ} (hsx : Squarefree x)
    (hx : rosserWeight D b x = 0) :
    ¬ ∀ m < (decPrimes x).length, (b = true ↔ m % 2 = 0) →
      (((decPrimes x).take m).prod : ℝ) * (((decPrimes x).getD m 0 : ℕ) : ℝ) ^ 3 < D := by
  intro hc
  have hw : rosserWeight D b x = (moebius x : ℝ) := by
    unfold rosserWeight
    rw [if_pos ⟨hsx, hc⟩]
  rw [hw] at hx
  have hmu : (ArithmeticFunction.moebius x : ℝ) ≠ 0 := by
    have h := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsx
    exact_mod_cast h
  exact hmu hx

/-- **Forward map.** A first-failure prefix times any divisor of the product of the primes
below its least prime factor again has vanishing Rosser weight. -/
private theorem prod_mem_failing (s : BoundingSieve) (D : ℝ) (b : Bool) {e f : ℕ}
    (he : e ∈ s.prodPrimes.divisors)
    (hwe : rosserWeight D b e = 0)
    (hw1 : rosserWeight D b (e / e.minFac) ≠ 0)
    (hf : f ∈ (∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), q).divisors) :
    e * f ∈ s.prodPrimes.divisors.filter (fun d => rosserWeight D b d = 0) := by
  classical
  set P := s.prodPrimes with hP
  set Pe := ∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q with hPe
  have hP0 : P ≠ 0 := s.prodPrimes_ne_zero
  have hsqP : Squarefree P := s.prodPrimes_squarefree
  have heP : e ∣ P := Nat.dvd_of_mem_divisors he
  have hsqE : Squarefree e := hsqP.squarefree_of_dvd heP
  have hne1 : e ≠ 1 := by
    intro h1
    rw [h1] at hwe
    have hone : rosserWeight D b 1 = 1 := by simp [rosserWeight, decPrimes]
    rw [hone] at hwe
    exact one_ne_zero hwe
  have hsqPe : Squarefree Pe := by
    apply hsqP.squarefree_of_dvd
    rw [← Nat.prod_primeFactors_of_squarefree hsqP]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hsqF : Squarefree f := hsqPe.squarefree_of_dvd (Nat.dvd_of_mem_divisors hf)
  -- the cutoff condition fails for `e` and holds for `e / e.minFac`
  have hnotcond : ¬ ∀ m < (decPrimes e).length, (b = true ↔ m % 2 = 0) →
      (((decPrimes e).take m).prod : ℝ) * (((decPrimes e).getD m 0 : ℕ) : ℝ) ^ 3 < D :=
    not_cond_of_weight_eq_zero hsqE hwe
  have hcond1 := (cond_of_weight_ne_zero hw1).2
  -- separation of the two prime sets
  have hsep : ∀ x ∈ decPrimes f, ∀ y ∈ decPrimes e, x < y := by
    intro x hx y hy
    have hxlt : x < e.minFac := by
      have hmem := primeFactor_lt_of_dvd_prod_filter
        (S := P.primeFactors.filter (fun q => q < e.minFac))
        (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
        (mem_decPrimes_iff.mp hx) (Nat.dvd_of_mem_divisors hf)
      exact (Finset.mem_filter.mp hmem).2
    have hyle : e.minFac ≤ y :=
      Nat.minFac_le_of_dvd (prime_of_mem_decPrimes hy).two_le (dvd_of_mem_decPrimes hy)
    linarith
  have hnotcond' := not_cond_mul hsqE hne1 hsqF hsep hcond1 hnotcond
  have hfP : f ∣ P := (Nat.dvd_of_mem_divisors hf).trans (by
    rw [← Nat.prod_primeFactors_of_squarefree hsqP]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have hnd : (decPrimes e ++ decPrimes f).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_decPrimes e, nodup_decPrimes f, ?_⟩
    intro x hx y hy hxy
    have h : y < x := hsep y hy x hx
    rw [hxy] at h
    exact absurd h (lt_irrefl y)
  have hdvd : e * f ∣ P := by
    have hR : (decPrimes e ++ decPrimes f).toFinset ⊆ P.primeFactors := by
      intro q hq
      rw [List.mem_toFinset, List.mem_append] at hq
      rcases hq with h | h
      · exact Nat.primeFactors_mono heP hP0 (mem_decPrimes_iff.mp h)
      · exact Nat.primeFactors_mono hfP hP0 (mem_decPrimes_iff.mp h)
    calc e * f = (decPrimes e ++ decPrimes f).prod := by
          rw [List.prod_append, prod_decPrimes e hsqE, prod_decPrimes f hsqF]
      _ = ∏ q ∈ (decPrimes e ++ decPrimes f).toFinset, q := by
          rw [List.prod_toFinset _ hnd]
          simp
      _ ∣ ∏ q ∈ P.primeFactors, q := Finset.prod_dvd_prod_of_subset _ _ _ hR
      _ = P := Nat.prod_primeFactors_of_squarefree hsqP
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hP0⟩, ?_⟩
  unfold rosserWeight
  rw [if_neg]
  exact fun h => hnotcond' h.2



/-- The primes of a divisor of the lower prime product are all below the least prime of `e`. -/
private theorem sep_of_dvd_prod_filter (s : BoundingSieve) {e f : ℕ}
    (hf : f ∈ (∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), q).divisors) :
    ∀ x ∈ decPrimes f, ∀ y ∈ decPrimes e, x < y := by
  intro x hx y hy
  have hxlt : x < e.minFac := by
    have hmem := primeFactor_lt_of_dvd_prod_filter
      (S := s.prodPrimes.primeFactors.filter (fun q => q < e.minFac))
      (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
      (mem_decPrimes_iff.mp hx) (Nat.dvd_of_mem_divisors hf)
    exact (Finset.mem_filter.mp hmem).2
  have hyle : e.minFac ≤ y :=
    Nat.minFac_le_of_dvd (prime_of_mem_decPrimes hy).two_le (dvd_of_mem_decPrimes hy)
  linarith

/-- The first-failure index of a prefix extended below by a lower prime product. -/
private theorem index_data_of_mem_B {D : ℝ} {b : Bool} {e : ℕ}
    (hsqE : Squarefree e) (hne1 : e ≠ 1)
    (hnot : ¬ ∀ m < (decPrimes e).length, (b = true ↔ m % 2 = 0) →
        (((decPrimes e).take m).prod : ℝ) * (((decPrimes e).getD m 0 : ℕ) : ℝ) ^ 3 < D)
    (hcond1 : ∀ j < (decPrimes (e / e.minFac)).length, (b = true ↔ j % 2 = 0) →
        (((decPrimes (e / e.minFac)).take j).prod : ℝ) *
          (((decPrimes (e / e.minFac)).getD j 0 : ℕ) : ℝ) ^ 3 < D) :
    (∀ j < (decPrimes e).length - 1, (b = true ↔ j % 2 = 0) →
        (((decPrimes e).take j).prod : ℝ) * (((decPrimes e).getD j 0 : ℕ) : ℝ) ^ 3 < D) ∧
      ¬ ((((decPrimes e).take ((decPrimes e).length - 1)).prod : ℝ) *
          (((decPrimes e).getD ((decPrimes e).length - 1) 0 : ℕ) : ℝ) ^ 3 < D) ∧
        (b = true ↔ ((decPrimes e).length - 1) % 2 = 0) := by
  set le := decPrimes e with hle
  set k := le.length with hkdef
  have hle_nil : le ≠ [] := by
    intro h
    apply hne1
    rw [← prod_decPrimes e hsqE, ← hle, h]
    simp
  have hk1 : 1 ≤ k := by
    rw [hkdef]
    cases h : le with
    | nil => exact absurd h hle_nil
    | cons x xs => simp
  have hdec1 : decPrimes (e / e.minFac) = le.take (k - 1) := by
    rw [hle, decPrimes_div_minFac hsqE hne1, List.dropLast_eq_take, hkdef]
  have hcond1' : ∀ j < (le.take (k - 1)).length, (b = true ↔ j % 2 = 0) →
      (((le.take (k - 1)).take j).prod : ℝ) * (((le.take (k - 1)).getD j 0 : ℕ) : ℝ) ^ 3 < D := by
    intro j hj hb
    have h1 := hcond1 j (by rwa [hdec1]) hb
    rwa [hdec1] at h1
  have hpass : ∀ j < k - 1, (b = true ↔ j % 2 = 0) →
      ((le.take j).prod : ℝ) * ((le.getD j 0 : ℕ) : ℝ) ^ 3 < D := by
    intro j hj hb
    have h1 := hcond1' j (by rw [List.length_take]; omega) hb
    rwa [List.take_take, Nat.min_eq_left (by omega : j ≤ k - 1),
      getD_take_of_lt (by omega : j < k - 1)] at h1
  obtain ⟨m, hm, hpar, hviol⟩ : ∃ m, m < k ∧ (b = true ↔ m % 2 = 0) ∧
      ¬ (((le.take m).prod : ℝ) * ((le.getD m 0 : ℕ) : ℝ) ^ 3 < D) := by
    by_contra hc
    apply hnot
    intro m hm hb
    by_contra hv
    exact hc ⟨m, by rwa [hkdef], hb, hv⟩
  have hmk : m = k - 1 := by
    rcases lt_or_eq_of_le (show m ≤ k - 1 by omega) with h | h
    · exact absurd (hpass m h hpar) hviol
    · exact h
  subst hmk
  exact ⟨hpass, hviol, hpar⟩

/-- **Round trip.** A first-failure prefix times a lower prime-product divisor splits the
product exactly at the prefix length. -/
private theorem decomp_round_trip (s : BoundingSieve) (D : ℝ) (b : Bool) {e f : ℕ}
    (he : e ∈ s.prodPrimes.divisors)
    (hwe : rosserWeight D b e = 0) (hw1 : rosserWeight D b (e / e.minFac) ≠ 0)
    (hf : f ∈ (∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), q).divisors) :
    (∀ j < (decPrimes e).length - 1, (b = true ↔ j % 2 = 0) →
        (((decPrimes (e * f)).take j).prod : ℝ) * (((decPrimes (e * f)).getD j 0 : ℕ) : ℝ) ^ 3 < D) ∧
      ¬ ((((decPrimes (e * f)).take ((decPrimes e).length - 1)).prod : ℝ) *
          (((decPrimes (e * f)).getD ((decPrimes e).length - 1) 0 : ℕ) : ℝ) ^ 3 < D) ∧
        (b = true ↔ ((decPrimes e).length - 1) % 2 = 0) ∧
        1 ≤ (decPrimes e).length ∧
        ((decPrimes (e * f)).take ((decPrimes e).length)).prod = e ∧
          ((decPrimes (e * f)).drop ((decPrimes e).length)).prod = f := by
  classical
  set P := s.prodPrimes with hP
  have hP0 : P ≠ 0 := s.prodPrimes_ne_zero
  have hsqP : Squarefree P := s.prodPrimes_squarefree
  have heP : e ∣ P := Nat.dvd_of_mem_divisors he
  have hsqE : Squarefree e := hsqP.squarefree_of_dvd heP
  have hne1 : e ≠ 1 := by
    intro h1
    rw [h1] at hwe
    have hone : rosserWeight D b 1 = 1 := by simp [rosserWeight, decPrimes]
    rw [hone] at hwe
    exact one_ne_zero hwe
  have hsqPe : Squarefree (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q) := by
    obtain ⟨c, hc⟩ := Finset.prod_dvd_prod_of_subset
      (P.primeFactors.filter (fun q => q < e.minFac)) P.primeFactors (fun q => q)
      (Finset.filter_subset _ _)
    refine hsqP.squarefree_of_dvd ?_
    calc (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q)
        ∣ ∏ i ∈ P.primeFactors, i := ⟨c, hc⟩
      _ = P := Nat.prod_primeFactors_of_squarefree hsqP
  have hsqF : Squarefree f := hsqPe.squarefree_of_dvd (Nat.dvd_of_mem_divisors hf)
  have hnot := not_cond_of_weight_eq_zero hsqE hwe
  have hcond1 := (cond_of_weight_ne_zero hw1).2
  obtain ⟨hpass, hviol, hpar⟩ := index_data_of_mem_B hsqE hne1 hnot hcond1
  have hsep := sep_of_dvd_prod_filter s hf
  have hmul : decPrimes (e * f) = decPrimes e ++ decPrimes f :=
    decPrimes_mul_of_lt e f hsqE hsqF hsep
  have hk1 : 1 ≤ (decPrimes e).length := by
    have hle_nil : decPrimes e ≠ [] := by
      intro h
      apply hne1
      rw [← prod_decPrimes e hsqE, h]
      simp
    cases h : decPrimes e with
    | nil => exact absurd h hle_nil
    | cons x xs => simp
  have hkpos : 1 ≤ (decPrimes e).length := hk1
  refine ⟨?_, ?_, hpar, hkpos, ?_, ?_⟩
  · intro j hj hb
    rw [hmul, cond_at_append_iff j (by omega)]
    exact hpass j hj hb
  · rw [hmul, cond_at_append_iff ((decPrimes e).length - 1) (by omega)]
    exact hviol
  · rw [hmul, List.take_append_of_le_length le_rfl, List.take_length]
    exact prod_decPrimes e hsqE
  · rw [hmul, List.drop_append_of_le_length le_rfl]
    simp only [List.drop_length, List.nil_append]
    exact prod_decPrimes f hsqF



/-- The product of the tail of a descending prime list divides the product of the primes
below the last entry of the first part. -/
private theorem drop_prod_dvd_filter (l : List ℕ) (hnd : l.Nodup) (hpr : ∀ p ∈ l, p.Prime)
    (hs : l.Pairwise (· ≥ ·)) {k : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l.length) :
    (l.drop k).prod ∣ ∏ q ∈ l.toFinset.filter (fun q => q < (l.take k).prod.minFac), q := by
  have hk1 : k - 1 < l.length := by omega
  have hminfac : (l.take k).prod.minFac = l[k - 1] := by
    have hh := minFac_prod_take l hnd hpr hs (m := k - 1) hk1
    rwa [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ 0 hk1] at hh
  have hfprod : (l.drop k).prod = ∏ q ∈ (l.drop k).toFinset, q := by
    rw [List.prod_toFinset _ (hnd.drop (i := k))]
    simp
  rw [hfprod, hminfac]
  refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
  intro q hq
  rw [List.mem_toFinset] at hq
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · rw [List.mem_toFinset]
    exact List.mem_of_mem_drop hq
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hq
  have hidx : j + k < l.length := by
    rw [List.length_drop] at hj
    omega
  have heq : q = l[k + j] := by
    rw [← hje, List.getElem_drop]
  rw [heq]
  have hidx2 : k + j < l.length := by omega
  have hle := pairwise_getElem_le_of_le hs hk1 hidx2 (by omega : k - 1 ≤ k + j)
  have hne : l[k + j] ≠ l[k - 1] := by
    intro hh
    have := (List.Nodup.getElem_inj_iff hnd).mp hh
    omega
  exact lt_of_le_of_ne hle hne

/-- **Backward map.** Every divisor with vanishing Rosser weight splits at its first failure. -/
private theorem decomp_exists (s : BoundingSieve) (D : ℝ) (b : Bool) {d : ℕ}
    (hd : d ∈ s.prodPrimes.divisors) (hwd : rosserWeight D b d = 0) :
    ∃ e f, e ∈ s.prodPrimes.divisors.filter
        (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0) ∧
      f ∈ (∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), q).divisors ∧
      e * f = d := by
  classical
  set P := s.prodPrimes with hP
  have hP0 : P ≠ 0 := s.prodPrimes_ne_zero
  have hsqP : Squarefree P := s.prodPrimes_squarefree
  have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
  have hsqD : Squarefree d := hsqP.squarefree_of_dvd hdP
  have hnot := not_cond_of_weight_eq_zero hsqD hwd
  obtain ⟨m, hm_lt, hpar, hviol, hmin⟩ := exists_first_failure hnot
  set l := decPrimes d with hl
  have hlen : (l.take (m + 1)).length = m + 1 := by
    rw [List.length_take]; omega
  refine ⟨(l.take (m + 1)).prod, (l.drop (m + 1)).prod, ?_, ?_, ?_⟩
  · -- the prefix is a first failure
    have hk1 : 1 ≤ m + 1 := by omega
    have hkl : m + 1 ≤ l.length := by omega
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hP0⟩, ?_, ?_⟩
    · refine ((List.take_sublist (m + 1) l).prod_dvd_prod).trans ?_
      rw [prod_decPrimes d hsqD]
      exact hdP
    · exact weight_prefix_eq_zero (nodup_decPrimes d) (prime_decPrimes d) (pairwise_decPrimes d)
        hk1 hkl (by rwa [show m + 1 - 1 = m by omega]) hviol
    · exact weight_prefix_div_ne_zero (nodup_decPrimes d) (prime_decPrimes d)
        (pairwise_decPrimes d) hk1 hkl hmin
  · -- the tail divides the lower prime product
    have hk1 : 1 ≤ m + 1 := by omega
    have hkl : m + 1 ≤ l.length := by omega
    refine Nat.mem_divisors.mpr ⟨?_, ?_⟩
    · refine (drop_prod_dvd_filter l (nodup_decPrimes d) (prime_decPrimes d)
        (pairwise_decPrimes d) hk1 hkl).trans ?_
      refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨?_, hq2⟩
      rw [List.mem_toFinset] at hq1
      have hfin : l.toFinset = d.primeFactors := by
        rw [hl]
        exact Finset.sort_toFinset (s := d.primeFactors) (r := (· ≥ ·))
      have hq2' : q ∈ l.toFinset := List.mem_toFinset.mpr hq1
      rw [hfin] at hq2'
      exact Nat.primeFactors_mono hdP hP0 hq2'
    · have hpe : (∏ q ∈ P.primeFactors.filter (fun q => q < (l.take (m + 1)).prod.minFac), q)
          = ∏ q ∈ P.primeFactors.filter (fun q => q < (l.take (m + 1)).prod.minFac), q := rfl
      rw [hpe]
      exact Finset.prod_ne_zero_iff.mpr (fun q hq =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero)
  · -- the two parts multiply to `d`
    rw [List.prod_take_mul_prod_drop]
    exact prod_decPrimes d hsqD



/-- Two squarefree numbers with separated prime sets are coprime. -/
private theorem coprime_of_sep {e f : ℕ} (hsqE : Squarefree e) (hsqF : Squarefree f)
    (hsep : ∀ x ∈ decPrimes f, ∀ y ∈ decPrimes e, x < y) : e.Coprime f := by
  have hnd : (decPrimes e ++ decPrimes f).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_decPrimes e, nodup_decPrimes f, ?_⟩
    intro x hx y hy hxy
    have h : y < x := hsep y hy x hx
    rw [hxy] at h
    exact absurd h (lt_irrefl y)
  have hprod : (decPrimes e ++ decPrimes f).prod = e * f := by
    rw [List.prod_append, prod_decPrimes e hsqE, prod_decPrimes f hsqF]
  have hsq : Squarefree ((decPrimes e ++ decPrimes f).prod) :=
    squarefree_list_prod _ hnd (fun p hp => by
      rcases List.mem_append.mp hp with h | h
      · exact prime_of_mem_decPrimes h
      · exact prime_of_mem_decPrimes h)
  rw [hprod] at hsq
  exact Nat.coprime_of_squarefree_mul hsq

/-- The prime factors of the product of the primes below a bound. -/
private theorem primeFactors_prod_filter (s : BoundingSieve) (e : ℕ) :
    (∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), q).primeFactors
      = s.prodPrimes.primeFactors.filter (fun q => q < e.minFac) :=
  Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)



/-- The product map from the (prefix, tail) pairs is injective. -/
private theorem mul_inj_of_mem_sigma (s : BoundingSieve) (D : ℝ) (b : Bool) {e1 f1 e2 f2 : ℕ}
    (h1 : e1 ∈ s.prodPrimes.divisors.filter
      (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0))
    (hg1 : f1 ∈ (∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e1.minFac), q).divisors)
    (h2 : e2 ∈ s.prodPrimes.divisors.filter
      (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0))
    (hg2 : f2 ∈ (∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e2.minFac), q).divisors)
    (h : e1 * f1 = e2 * f2) : e1 = e2 ∧ f1 = f2 := by
  classical
  obtain ⟨he1, hwe1, hw11⟩ := Finset.mem_filter.mp h1
  obtain ⟨he2, hwe2, hw12⟩ := Finset.mem_filter.mp h2
  obtain ⟨hpass1, hviol1, hpar1, hk1pos, htake1, hdrop1⟩ := decomp_round_trip s D b he1 hwe1 hw11 hg1
  obtain ⟨hpass2, hviol2, hpar2, hk2pos, htake2, hdrop2⟩ := decomp_round_trip s D b he2 hwe2 hw12 hg2
  set k1 := (decPrimes e1).length with hk1
  set k2 := (decPrimes e2).length with hk2
  have hk : k1 = k2 := by
    have hle : k1 ≤ k2 := by
      by_contra hcon
      have hlt : k2 < k1 := not_le.mp hcon
      have h1' : (((decPrimes (e2 * f2)).take (k2 - 1)).prod : ℝ) *
          (((decPrimes (e2 * f2)).getD (k2 - 1) 0 : ℕ) : ℝ) ^ 3 < D := by
        have hh := hpass1 (k2 - 1) (by omega) hpar2
        rwa [h] at hh
      exact absurd h1' hviol2
    have hge : k2 ≤ k1 := by
      by_contra hcon
      have hlt : k1 < k2 := not_le.mp hcon
      have h2' : (((decPrimes (e1 * f1)).take (k1 - 1)).prod : ℝ) *
          (((decPrimes (e1 * f1)).getD (k1 - 1) 0 : ℕ) : ℝ) ^ 3 < D := by
        have hh := hpass2 (k1 - 1) (by omega) hpar1
        rwa [← h] at hh
      exact absurd h2' hviol1
    exact le_antisymm hle hge
  have heqe : e1 = e2 := by
    rw [← htake1, hk, h]
    exact htake2
  refine ⟨heqe, ?_⟩
  have he0 : e2 ≠ 0 := by
    have := Nat.dvd_of_mem_divisors he2
    have hP0 := s.prodPrimes_ne_zero
    exact fun h0 => hP0 (Nat.eq_zero_of_zero_dvd (h0 ▸ this))
  have h2 : e2 * f1 = e2 * f2 := by
    rw [← heqe] at h ⊢
    exact h
  clear h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he0) h2

/-- The failing-divisor sum equals the Buchstab tail over first-failure prefixes. -/
private theorem failing_sum_eq (s : BoundingSieve) (D : ℝ) (b : Bool) :
    ∑ d ∈ s.prodPrimes.divisors.filter (fun d => rosserWeight D b d = 0),
        (moebius d : ℝ) * s.nu d
    = ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0),
        (moebius e : ℝ) * s.nu e *
          ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q) := by
  classical
  set P := s.prodPrimes with hP
  have hP0 : P ≠ 0 := s.prodPrimes_ne_zero
  have hsqP : Squarefree P := s.prodPrimes_squarefree
  -- the sigma sum equals the failing sum
  have hA : (∑ a ∈ (P.divisors.filter
        (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0)).sigma
          (fun e => (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q).divisors),
        (moebius (a.1 * a.2) : ℝ) * s.nu (a.1 * a.2))
      = ∑ d ∈ P.divisors.filter (fun d => rosserWeight D b d = 0), (moebius d : ℝ) * s.nu d := by
    refine Finset.sum_bij (fun a _ => a.1 * a.2) ?_ ?_ ?_ ?_
    · rintro ⟨e, f⟩ ha
      obtain ⟨heB, hf⟩ := Finset.mem_sigma.mp ha
      obtain ⟨he, hwe, hw1⟩ := Finset.mem_filter.mp heB
      exact prod_mem_failing s D b he hwe hw1 hf
    · rintro ⟨e1, f1⟩ ha1 ⟨e2, f2⟩ ha2 h
      simp only at h
      obtain ⟨heB1, hf1⟩ := Finset.mem_sigma.mp ha1
      obtain ⟨heB2, hf2⟩ := Finset.mem_sigma.mp ha2
      have hh := mul_inj_of_mem_sigma s D b heB1 hf1 heB2 hf2 h
      exact Sigma.ext hh.1 (heq_of_eq hh.2)
    · intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
      obtain ⟨e, f, heB, hf, hprod⟩ := decomp_exists s D b hd1 hd2
      exact ⟨⟨e, f⟩, Finset.mem_sigma.mpr ⟨heB, hf⟩, hprod⟩
    · intro a ha
      rfl
  rw [← hA, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨he, hwe, hw1⟩ := Finset.mem_filter.mp he
  have hsqE : Squarefree e := hsqP.squarefree_of_dvd (Nat.dvd_of_mem_divisors he)
  have hprod : ∀ f ∈ (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q).divisors,
      (moebius (e * f) : ℝ) * s.nu (e * f)
        = ((moebius e : ℝ) * s.nu e) * ((moebius f : ℝ) * s.nu f) := by
    intro f hf
    have hsqF : Squarefree f := by
      have : Squarefree (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q) := by
        obtain ⟨c, hc⟩ := Finset.prod_dvd_prod_of_subset
          (P.primeFactors.filter (fun q => q < e.minFac)) P.primeFactors (fun q => q)
          (Finset.filter_subset _ _)
        refine hsqP.squarefree_of_dvd ?_
        calc (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q)
            ∣ ∏ i ∈ P.primeFactors, i := ⟨c, hc⟩
          _ = P := Nat.prod_primeFactors_of_squarefree hsqP
      exact this.squarefree_of_dvd (Nat.dvd_of_mem_divisors hf)
    have hcop := coprime_of_sep hsqE hsqF (sep_of_dvd_prod_filter s hf)
    have hgcd : e.gcd f = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (m := e) (n := f) hgcd
    have hn := s.nu_mult.map_mul_of_coprime (m := e) (n := f) hgcd
    rw [hm, hn]
    push_cast
    ring
  have hsqPe : Squarefree (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q) := by
    obtain ⟨c, hc⟩ := Finset.prod_dvd_prod_of_subset
      (P.primeFactors.filter (fun q => q < e.minFac)) P.primeFactors (fun q => q)
      (Finset.filter_subset _ _)
    refine hsqP.squarefree_of_dvd ?_
    calc (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q)
        ∣ ∏ i ∈ P.primeFactors, i := ⟨c, hc⟩
      _ = P := Nat.prod_primeFactors_of_squarefree hsqP
  calc ∑ f ∈ (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q).divisors,
        (moebius (e * f) : ℝ) * s.nu (e * f)
      = ∑ f ∈ (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q).divisors,
          ((moebius e : ℝ) * s.nu e) * ((moebius f : ℝ) * s.nu f) := Finset.sum_congr rfl hprod
    _ = ((moebius e : ℝ) * s.nu e) *
          ∑ f ∈ (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q).divisors,
            ((moebius f : ℝ) * s.nu f) := by
        rw [Finset.mul_sum]
    _ = ((moebius e : ℝ) * s.nu e) *
          ∏ q ∈ (∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), q).primeFactors,
            (1 - s.nu q) := by
        rw [ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
          s.nu s.nu_mult hsqPe]
    _ = ((moebius e : ℝ) * s.nu e) *
          ∏ q ∈ P.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q) := by
        rw [primeFactors_prod_filter]



/-- LEAF: Iwaniec-Kowalski (6.6)-(6.8), Buchstab decomposition of a Rosser sum; Opera de Cribro
Section 6.3. Class MEDIUM, a finite combinatorial identity. For every level `D` and either
sign `b`, `Σ_{d∣P} λ^b_d g(d) = V(P) - Σ_{e ∈ B^b} μ(e) g(e) V(p(e))`, where `B^b` is the set of
divisors `e ∣ P` that fail the Rosser cut-off while `e / p(e)` passes it, `p(e) = e.minFac` is
the least prime factor, and `V(p) = ∏_{q ∣ P, q < p} (1 - g(q))`. Proof: every `d ∣ P` failing
the cut-off factors uniquely as `d = e f` with `e ∈ B^b` its prefix up to the first failing
prime and `f ∣ P(p(e))`, and `Σ_{f ∣ P(p)} μ(f) g(f) = V(p)`. -/
theorem rosser_mainSum_buchstab (s : BoundingSieve) (D : ℝ) (b : Bool) :
    s.mainSum (rosserWeight D b) = (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) -
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0),
        (ArithmeticFunction.moebius e : ℝ) * s.nu e *
          ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q) := by
  classical
  have hmain : s.mainSum (rosserWeight D b)
      = ∑ d ∈ s.prodPrimes.divisors, rosserWeight D b d * s.nu d := rfl
  rw [hmain]
  set P := s.prodPrimes with hP
  have hsqP : Squarefree P := s.prodPrimes_squarefree
  have hsplit : ∑ d ∈ P.divisors, rosserWeight D b d * s.nu d
      = (∑ d ∈ P.divisors, (moebius d : ℝ) * s.nu d)
        - ∑ d ∈ P.divisors.filter (fun d => rosserWeight D b d = 0),
            (moebius d : ℝ) * s.nu d := by
    have h1 : ∀ d ∈ P.divisors, rosserWeight D b d ≠ 0 →
        rosserWeight D b d = (moebius d : ℝ) := by
      intro d _ hne
      obtain ⟨hsq, hcond⟩ := cond_of_weight_ne_zero hne
      unfold rosserWeight
      rw [if_pos ⟨hsq, hcond⟩]
    have hz : ∑ d ∈ P.divisors.filter (fun d => rosserWeight D b d = 0),
        rosserWeight D b d * s.nu d = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      rw [(Finset.mem_filter.mp hd).2, zero_mul]
    have hne : P.divisors.filter (fun d => ¬ rosserWeight D b d = 0)
        = P.divisors.filter (fun d => rosserWeight D b d ≠ 0) := rfl
    have h2 : ∑ d ∈ P.divisors.filter (fun d => rosserWeight D b d ≠ 0),
        rosserWeight D b d * s.nu d
        = ∑ d ∈ P.divisors.filter (fun d => rosserWeight D b d ≠ 0),
            (moebius d : ℝ) * s.nu d := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [h1 d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2]
    have hpart := Finset.sum_filter_add_sum_filter_not P.divisors
      (fun d => rosserWeight D b d = 0) (fun d => rosserWeight D b d * s.nu d)
    rw [hne] at hpart
    have hpart2 := Finset.sum_filter_add_sum_filter_not P.divisors
      (fun d => rosserWeight D b d = 0) (fun d => (moebius d : ℝ) * s.nu d)
    rw [hne] at hpart2
    rw [hz, zero_add, h2] at hpart
    linarith
  have hmu : (∑ d ∈ P.divisors, (moebius d : ℝ) * s.nu d)
      = ∏ p ∈ P.primeFactors, (1 - s.nu p) :=
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
      s.nu s.nu_mult hsqP).symm
  have htail := failing_sum_eq s D b
  rw [hsplit, hmu, ← htail]


/-- LEAF: Iwaniec-Kowalski (6.30) and the remark after it, parity of the first failure of the
Rosser cut-off; Opera de Cribro Section 6.3. Class MEDIUM. If `e ∣ P` fails the cut-off while
`e / p(e)` passes it, the failing index is the last one, so the number of prime factors of `e`
is odd for the upper weights and even for the lower weights: `μ(e) = -1` for `b = true` and
`μ(e) = 1` for `b = false`. -/
theorem moebius_of_first_failure (s : BoundingSieve) (D : ℝ) (b : Bool) {e : ℕ}
    (he : e ∈ s.prodPrimes.divisors.filter
      (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0)) :
    (ArithmeticFunction.moebius e : ℝ) = if b = true then -1 else 1 := by
  obtain ⟨hediv, hw0, hw1⟩ := Finset.mem_filter.mp he
  have hdvdP : e ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hediv
  have hsq : Squarefree e := Squarefree.squarefree_of_dvd hdvdP s.prodPrimes_squarefree
  have hne1 : e ≠ 1 := by
    rintro rfl
    rw [Nat.minFac_one, Nat.div_one] at hw1
    exact hw1 hw0
  have hp : e.minFac.Prime := Nat.minFac_prime hne1
  obtain ⟨d, hdef⟩ : ∃ d, d = e / e.minFac := ⟨_, rfl⟩
  rw [← hdef] at hw1
  have hed : e = d * e.minFac := by
    rw [hdef]; exact (Nat.div_mul_cancel (Nat.minFac_dvd e)).symm
  have hde : d ∣ e := ⟨e.minFac, hed⟩
  have hdsq : Squarefree d := hsq.squarefree_of_dvd hde
  have hmin : ∀ q ∈ d.primeFactors, e.minFac < q := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hle : e.minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le (hqd.trans hde)
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have h2 : e.minFac * e.minFac ∣ d * e.minFac := Nat.mul_dvd_mul_right (h ▸ hqd) _
      rw [← hed] at h2
      have := Nat.isUnit_iff.mp (hsq _ h2)
      exact hp.one_lt.ne' this
  have hw := rosserWeight_mul_smallest D b hdsq hp hmin
  rw [← hed] at hw
  rw [hw] at hw0
  by_cases hc : ((b = true ↔ (decPrimes d).length % 2 = 0) →
      (d : ℝ) * (e.minFac : ℝ) ^ 3 < D)
  · rw [if_pos hc, neg_eq_zero] at hw0
    exact absurd hw0 hw1
  obtain ⟨hpar, -⟩ := not_imp.mp hc
  have hnot : ¬ e.minFac ∣ d := fun h =>
    lt_irrefl _ (hmin _ (Nat.mem_primeFactors.mpr ⟨hp, h, hdsq.ne_zero⟩))
  have hcop : d.Coprime e.minFac := (hp.coprime_iff_not_dvd.mpr hnot).symm
  have hmue : (moebius e : ℝ) = -(moebius d : ℝ) := by
    rw [hed, isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hp]
    push_cast
    ring
  have hcard : cardFactors d = (decPrimes d).length := by
    have hh := (cardDistinctFactors_eq_cardFactors_iff_squarefree hdsq.ne_zero).mpr hdsq
    rw [← hh]
    simp only [decPrimes, Finset.length_sort, ← Nat.toFinset_factors,
      List.card_toFinset, cardDistinctFactors_apply]
  have hmu : (moebius d : ℝ) = (-1 : ℝ) ^ (decPrimes d).length := by
    rw [moebius_apply_of_squarefree hdsq]
    push_cast
    rw [hcard]
  rw [hmue, hmu, neg_one_pow_eq_pow_mod_two]
  cases b
  · have h1 : (decPrimes d).length % 2 = 1 := by simp at hpar; omega
    simp [h1]
  · have h0 : (decPrimes d).length % 2 = 0 := by simpa using hpar
    simp [h0]

/-- The Rosser sum in terms of the unsigned Buchstab tail, from the two combinatorial leaves. -/
theorem rosser_mainSum_eq_tail (s : BoundingSieve) (D : ℝ) (b : Bool) :
    s.mainSum (rosserWeight D b) = (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) -
      (if b = true then -1 else 1) *
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D b e = 0 ∧ rosserWeight D b (e / e.minFac) ≠ 0),
        s.nu e * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q) := by
  rw [rosser_mainSum_buchstab, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [moebius_of_first_failure s D b he, mul_assoc]

end LeanLab.AlmostPrimeSums.Decomp1527bFeed1122JR

namespace LeanLab.AlmostPrimeSums.Decomp1527b
open Finset Real BoundingSieve LeanLab.AlmostPrimeSums.Decomp1527a

/-- The unsigned upper first failure tail has the exact coefficient
of Iwaniec p. 172 Theorem 1. The signs follow from the finite
Buchstab expansion on BJS pp. 10 to 11 equations 28 and 34. -/
theorem rosser_upper_tail_le_of_comparison759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ≤ D → D ≤ z ^ 5 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D true e = 0 ∧ rosserWeight D true (e / e.minFac) ≠ 0),
        s.nu e * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q)
      ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (Fsieve (log D / log z) - 1 + C * log D ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨C, hC, hmain⟩ := jr_mainSum_upper K hK
  refine ⟨C, hC, ?_⟩
  intro s z D hz hzD hDz hP hden
  have hm := hmain s z D hz hzD hDz hP hden
  have he := Decomp1527bFeed1122JR.rosser_mainSum_eq_tail s D true
  simp only [ite_true, neg_mul] at he
  nlinarith only [hm, he]

/-- The unsigned lower first failure tail has the exact coefficient
of Iwaniec p. 172 Theorem 1. The signs follow from the finite
Buchstab expansion on BJS pp. 10 to 11 equations 28 and 34. -/
theorem rosser_lower_tail_le_of_comparison759 (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 2 ≤ D → D ≤ z ^ 4 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D false e = 0 ∧ rosserWeight D false (e / e.minFac) ≠ 0),
        s.nu e * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q)
      ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (1 - fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨C, hC, hmain⟩ := jr_mainSum_lower K hK
  refine ⟨C, hC, ?_⟩
  intro s z D hz hzD hDz hP hden
  have hm := hmain s z D hz hzD hDz hP hden
  have he := Decomp1527bFeed1122JR.rosser_mainSum_eq_tail s D false
  simp only [Bool.false_eq_true, ite_false, one_mul] at he
  nlinarith only [hm, he]

end LeanLab.AlmostPrimeSums.Decomp1527b

namespace LeanLab.AlmostPrimeSums.Decomp1527bFeed1122JR
open Finset Real ArithmeticFunction BoundingSieve LeanLab.AlmostPrimeSums.Decomp1527a
open LeanLab.AlmostPrimeSums.Decomp1527b
attribute [local instance] Classical.propDecidable

/-- LEAF: Iwaniec-Kowalski Theorem 11.13 and its proof via the iterated
Buchstab bounds `T_n` and the delay differential equations for `F`, `f`; Halberstam-Richert
Theorem 8.4; Opera de Cribro Chapter 11. Class HARD. Upper Buchstab tail: given `K ≥ 0` there
is `C > 0` with `Σ_{e ∈ B^+} g(e) V(p(e)) ≤ V(z)(F(s) - 1 + C (log D)^{-1/3})`,
`s = log D / log z`, for every sieve problem with all primes of `P` below `z`, density
`Ω₁(K)` and `2 ≤ z ≤ D ≤ z⁵`. -/
theorem rosser_upper_tail_le (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ≤ D → D ≤ z ^ 5 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D true e = 0 ∧ rosserWeight D true (e / e.minFac) ≠ 0),
        s.nu e * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q)
      ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (Fsieve (log D / log z) - 1 + C * log D ^ (-(1 / 3 : ℝ))) := by
  exact Decomp1527b.rosser_upper_tail_le_of_comparison759 K hK

/-- LEAF: Iwaniec-Kowalski Theorem 11.13 and its proof, lower half; Halberstam-Richert
Theorem 8.3; Opera de Cribro Chapter 11. Class HARD. Lower Buchstab tail: given `K ≥ 0` there
is `C > 0` with `Σ_{e ∈ B^-} g(e) V(p(e)) ≤ V(z)(1 - f(s) + C (log D)^{-1/3})`,
`s = log D / log z`, for every sieve problem with all primes of `P` below `z`, density
`Ω₁(K)`, `2 ≤ z` and `z² ≤ D ≤ z⁴`. -/
theorem rosser_lower_tail_le (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 2 ≤ D → D ≤ z ^ 4 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      ∑ e ∈ s.prodPrimes.divisors.filter
          (fun e => rosserWeight D false e = 0 ∧ rosserWeight D false (e / e.minFac) ≠ 0),
        s.nu e * ∏ q ∈ s.prodPrimes.primeFactors.filter (fun q => q < e.minFac), (1 - s.nu q)
      ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (1 - fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ))) := by
  exact Decomp1527b.rosser_lower_tail_le_of_comparison759 K hK

/-- **Parent `Decomp1527b.jr_mainSum_upper`, assembled from the leaves** `rosser_mainSum_buchstab`,
`moebius_of_first_failure`, `rosser_upper_tail_le`. Same statement as the parent. -/
theorem jr_mainSum_upper_of_leaves (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ≤ D → D ≤ z ^ 5 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      s.mainSum (rosserWeight D true) ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (Fsieve (log D / log z) + C * log D ^ (-(1 / 3 : ℝ))) := by
  obtain ⟨C, hC, h⟩ := rosser_upper_tail_le K hK
  refine ⟨C, hC, fun s z D hz hzD hDz hP hden => ?_⟩
  have ht := h s z D hz hzD hDz hP hden
  rw [rosser_mainSum_eq_tail]
  simp only [if_true]
  linarith

/-- **Parent `Decomp1527b.jr_mainSum_lower`, assembled from the leaves** `rosser_mainSum_buchstab`,
`moebius_of_first_failure`, `rosser_lower_tail_le`. Same statement as the parent. -/
theorem jr_mainSum_lower_of_leaves (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : BoundingSieve) (z D : ℝ), 2 ≤ z → z ^ 2 ≤ D → D ≤ z ^ 4 →
      (∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) → LinearDensity s K →
      (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) *
        (fsieve (log D / log z) - C * log D ^ (-(1 / 3 : ℝ))) ≤ s.mainSum (rosserWeight D false) := by
  obtain ⟨C, hC, h⟩ := rosser_lower_tail_le K hK
  refine ⟨C, hC, fun s z D hz hzD hDz hP hden => ?_⟩
  have ht := h s z D hz hzD hDz hP hden
  rw [rosser_mainSum_eq_tail]
  simp only [Bool.false_eq_true, if_false]
  linarith

end LeanLab.AlmostPrimeSums.Decomp1527bFeed1122JR
