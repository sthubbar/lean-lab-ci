/-
Teräväinen, arXiv:1611.08585v2, lower sieve in displays 6.4 and 6.5.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Theorem65
import LeanLab.Teravainen2016.TypeIISaving
import LeanLab.Teravainen2016.MertensMod4Bias
import LeanLab.AlmostPrimes.Decomp1528b
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open Finset Filter Topology
open scoped Classical

namespace LeanLab.Teravainen2016.P06

private noncomputable def primes981 (z : ℝ) : Finset ℕ :=
  (range ⌈z⌉₊).filter fun p => p.Prime ∧ p % 4 = 3

private noncomputable def permitted981 (K : ℤ) (z : ℝ) : Finset ℕ :=
  (primes981 z).filter fun p : ℕ => ¬ (p : ℤ) ∣ K

private noncomputable def moduli981 (D z : ℝ) (P : Finset ℕ) : Finset ℕ :=
  (range (⌊D⌋₊ + 1)).filter fun d =>
    SemilinearSupport false D z d ∧ d ∣ ∏ p ∈ P, p

private noncomputable def volume981 (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))

private noncomputable def scale981 (σ : ℝ) : ℝ :=
  Real.sqrt (Real.pi / Real.exp Real.eulerMascheroniConstant * σ)

/-- LEAF: MEDIUM. Teräväinen, page 24, display 6.4.
The signed lower weight sum over the divisors of one predecessor minorizes the sifted indicator.
The support is the lower support of Theorem 1.5 on pages 3 to 4.
John Friedlander and Henryk Iwaniec, Opera de cribro, AMS Colloquium Publications 57,
2010, displays 6.27 and 6.55. https://doi.org/10.1090/coll/057 -/
theorem leaf_981_lower_indicator (D z : ℝ) (P : Finset ℕ) (hD : 1 ≤ D) (hzD : z ≤ D)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) < z) (m : ℤ) :
    (∑ d ∈ (moduli981 D z P).filter (fun d : ℕ => (d : ℤ) ∣ m),
      semilinearWeight false D z d) ≤
        if ∀ p ∈ P, ¬ (p : ℤ) ∣ m then 1 else 0 := by
  classical
  let γ := P.filter fun p : ℕ => (p : ℤ) ∣ m
  let J := (moduli981 D z P).filter fun d : ℕ => (d : ℤ) ∣ m
  let pr (T : Finset ℕ) : ℕ := ∏ p ∈ T, p
  let A (T : Finset ℕ) := SemilinearSupport false D z (pr T)
  let weight := semilinearWeight false D z
  have hγP : γ ⊆ P := filter_subset _ _
  have primeIn {T : Finset ℕ} (hT : T ⊆ P) {p : ℕ} (hp : p ∈ T) : p.Prime :=
    (hP p (hT hp)).1
  have productSq {T : Finset ℕ} (hT : T ⊆ P) : Squarefree (pr T) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primeIn hT hp)
        (primeIn hT hq)).mpr hpq)
    · exact fun p hp => (primeIn hT hp).squarefree
  have factors {T : Finset ℕ} (hT : T ⊆ P) : (pr T).primeFactors = T :=
    Nat.primeFactors_prod fun _ hp => primeIn hT hp
  have hMobius {T : Finset ℕ} (hT : T ⊆ P) :
      (ArithmeticFunction.moebius (pr T) : ℝ) = (-1 : ℝ) ^ T.card := by
    have hs := productSq hT
    have hc :=
      (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hs.ne_zero).mpr hs
    have hcard : ArithmeticFunction.cardFactors (pr T) = T.card := by
      rw [← hc]
      simp only [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset,
        Nat.toFinset_factors, factors hT]
    rw [ArithmeticFunction.moebius_apply_of_squarefree hs, hcard]
    norm_cast
  have hProductDvd {T : Finset ℕ} (hT : T ⊆ γ) : (pr T : ℤ) ∣ m := by
    apply Int.natCast_dvd.mpr
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (primeIn (hT.trans hγP) hp) (primeIn (hT.trans hγP) hq)).mpr hpq)
    · exact fun p hp => Int.natCast_dvd.mp (mem_filter.mp (hT hp)).2
  -- Reindex the surviving moduli by subsets of the primes dividing the predecessor.
  have hJSub : J ⊆ γ.powerset.image pr := by
    intro d hd
    obtain ⟨hMod, hDiv⟩ := mem_filter.mp hd
    obtain ⟨_, _, hDP⟩ := mem_filter.mp hMod
    have hDP' : d ∣ pr P := hDP
    have hSq := (productSq (Subset.rfl : P ⊆ P)).squarefree_of_dvd hDP'
    refine mem_image.mpr ⟨d.primeFactors, mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hSq⟩
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpP : p ∈ P := by
      rw [← factors (Subset.rfl : P ⊆ P)]
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans hDP', (productSq (Subset.rfl : P ⊆ P)).ne_zero⟩
    exact mem_filter.mpr ⟨hpP, (Int.natCast_dvd_natCast.mpr hpd).trans hDiv⟩
  have hsum : ∑ d ∈ J, weight d = ∑ T ∈ γ.powerset, if A T then (-1 : ℝ) ^ T.card else 0 := by
    calc
      _ = ∑ d ∈ γ.powerset.image pr, weight d := by
        apply sum_subset hJSub
        intro d hd hnot
        obtain ⟨T, hT, rfl⟩ := mem_image.mp hd
        have hTγ := mem_powerset.mp hT
        have hn : ¬ A T := by
          intro hs
          apply hnot
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hs.1)),
            hs, prod_dvd_prod_of_subset T P id (hTγ.trans hγP)⟩, hProductDvd hTγ⟩
        exact ite_eq_right hn
      _ = ∑ T ∈ γ.powerset, weight (pr T) := by
        apply sum_image
        intro T hT U hU heq
        rw [← factors ((mem_powerset.mp hT).trans hγP),
          ← factors ((mem_powerset.mp hU).trans hγP), heq]
      _ = _ := by
        apply sum_congr rfl
        intro T hT
        simp only [weight, semilinearWeight, hMobius ((mem_powerset.mp hT).trans hγP), A]
  have hAvoid : (∀ p ∈ P, ¬ (p : ℤ) ∣ m) ↔ γ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    simp only [γ, mem_filter, not_and]
  change (∑ d ∈ J, weight d) ≤ _
  rw [hsum]
  by_cases hγ : γ = ∅
  · rw [ite_eq_left (hAvoid.mpr hγ)]
    simp [hγ, A, pr, semilinearSupport_one false hD]
  rw [ite_eq_right (fun h => hγ (hAvoid.mp h))]
  let ν := γ.min' (nonempty_iff_ne_empty.mpr hγ)
  have hν : ν ∈ γ := min'_mem _ _
  have hνp := primeIn hγP hν
  have hνz := (hP ν (hγP hν)).2
  have hMin {T : Finset ℕ} (hT : T ⊆ γ) (hνT : ν ∉ T) :
      ∀ p ∈ T, ν < p := by
    intro p hp
    exact lt_of_le_of_ne (min'_le γ p (hT hp)) (fun h => hνT (h ▸ hp))
  have hSupport (l : List ℕ) (hl : l.Pairwise (fun p q => q < p))
      (hlp : ∀ p ∈ l, p.Prime ∧ (p : ℝ) ≤ z) :
      SemilinearSupport false D z l.prod ↔ (l.prod : ℝ) ≤ D ∧
        ∀ i : ℕ, i < l.length → i % 2 = 1 →
          ((l.take i).prod : ℝ) * (l.getD i 1 : ℝ) ^ 2 ≤ D := by
    constructor
    · rintro ⟨hlevel, ls, hprod, hls, hprimes, hcut⟩
      have hperm : ls.Perm l :=
        (Nat.primeFactorsList_unique hprod (fun p hp => (hprimes p hp).1)).trans
          (Nat.primeFactorsList_unique rfl (fun p hp => (hlp p hp).1)).symm
      have hEq : ls = l := hperm.eq_of_pairwise' (r := (· ≥ ·))
        (hls.imp fun h => h.le) (hl.imp fun h => h.le)
      subst ls
      refine ⟨hlevel, ?_⟩
      intro i hi hio
      have hindex : 2 * ((i + 1) / 2) - 1 = i := by omega
      have hk := hcut ((i + 1) / 2) (by omega) (by simp; omega)
      simpa only [Bool.false_eq_true, ite_false, hindex] using hk
    · rintro ⟨hlevel, hcut⟩
      refine ⟨hlevel, l, rfl, hl, hlp, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      intro k hk hkl
      exact hcut (2 * k - 1) (by omega) (by omega)
  -- Appending the least prime adds no new even-position test to an even list.
  have hPair {T : Finset ℕ} (hT : T ⊆ γ) (hn : ν ∉ T) :
      (A (insert ν T) → A T) ∧ (Even T.card → A T → A (insert ν T)) := by
    let l := T.sort (· ≥ ·)
    have hlmem {p : ℕ} (hp : p ∈ l) : p ∈ T := by simpa [l] using hp
    have hlbetter : l.Pairwise (fun p q => q < p) := by
      have hsort : l.Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
      have hnd : l.Nodup := Finset.sort_nodup _ _
      exact (hsort.and hnd).imp (fun h => lt_of_le_of_ne h.1 (Ne.symm h.2))
    have hlPr (p : ℕ) (hp : p ∈ l) : p.Prime ∧ (p : ℝ) ≤ z :=
      ⟨(hP p (hγP (hT (hlmem hp)))).1, (hP p (hγP (hT (hlmem hp)))).2.le⟩
    have hAppend : (l ++ [ν]).Pairwise (fun p q => q < p) := by
      simp only [List.pairwise_append, List.pairwise_singleton, true_and, List.mem_singleton]
      exact ⟨hlbetter, fun p hp q hq => hq.symm ▸ hMin hT hn p (hlmem hp)⟩
    have hAppendPr (p : ℕ) (hp : p ∈ l ++ [ν]) : p.Prime ∧ (p : ℝ) ≤ z := by
      rcases List.mem_append.mp hp with hp | hp
      · exact hlPr p hp
      · have heq := List.mem_singleton.mp hp
        subst p
        exact ⟨hνp, hνz.le⟩
    have hlprod : l.prod = pr T :=
      (Finset.sort_perm_toList _ _).prod_eq.trans (Finset.prod_toList _)
    have hAppendProd : (l ++ [ν]).prod = pr (insert ν T) := by
      simp [pr, prod_insert hn, ← hlprod, mul_comm]
    have hShort := hSupport l hlbetter hlPr
    have hLong := hSupport (l ++ [ν]) hAppend hAppendPr
    have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hνp.one_lt.le
    have hEqPrefix (i : ℕ) (hi : i < l.length) :
        (((l ++ [ν]).take i).prod : ℝ) * ((l ++ [ν]).getD i 1 : ℝ) ^ 2 =
          ((l.take i).prod : ℝ) * (l.getD i 1 : ℝ) ^ 2 := by
      rw [List.take_append_of_le_length hi.le]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    constructor
    · intro ha
      obtain ⟨hSize, hGuard⟩ := hLong.mp (hAppendProd ▸ ha)
      change SemilinearSupport false D z (pr T)
      rw [← hlprod]
      refine hShort.mpr ⟨?_, ?_⟩
      · calc
          (l.prod : ℝ) ≤ (l.prod : ℝ) * ν := le_mul_of_one_le_right (by positivity) hν1
          _ = ((l ++ [ν]).prod : ℝ) := by simp
          _ ≤ D := hSize
      · intro i hi ho
        rw [← hEqPrefix i hi]
        apply hGuard i _ ho
        simp only [List.length_append, List.length_singleton]
        omega
    · intro he ha
      have hal : SemilinearSupport false D z l.prod := hlprod ▸ ha
      obtain ⟨_, hGuard⟩ := hShort.mp hal
      have hEven : l.length % 2 = 0 := by simpa [l, Nat.even_iff] using he
      change SemilinearSupport false D z (pr (insert ν T))
      rw [← hAppendProd]
      refine hLong.mpr ⟨?_, ?_⟩
      · by_cases hl : l = []
        · simpa [hl] using hνz.le.trans hzD
        · have hLen : 0 < l.length := List.length_pos_iff.mpr hl
          let i := l.length - 1
          have hi : i < l.length := by omega
          have hOdd : i % 2 = 1 := by omega
          let q := l[i]
          have hq : q ∈ l := List.getElem_mem hi
          have hqν : (ν : ℝ) ≤ q := by exact_mod_cast (hMin hT hn q (hlmem hq)).le
          have hqi : l.getD i 1 = q := List.getD_eq_getElem l 1 hi
          have hCut := hGuard i hi hOdd
          rw [hqi] at hCut
          have hdecomp : (l.take i).prod * q = l.prod := by
            have hd : l.drop i = [q] := by
              rw [List.drop_eq_getElem_cons hi, show i + 1 = l.length by omega, List.drop_length]
            have h := congrArg List.prod (List.take_append_drop i l)
            simpa only [List.prod_append, hd, List.prod_singleton] using h
          have hProdReal : ((l.take i).prod : ℝ) * q = (l.prod : ℝ) := by exact_mod_cast hdecomp
          calc
            ((l ++ [ν]).prod : ℝ) = (l.prod : ℝ) * ν := by simp
            _ ≤ (l.prod : ℝ) * q := mul_le_mul_of_nonneg_left hqν (by positivity)
            _ = ((l.take i).prod : ℝ) * (q : ℝ) ^ 2 := by rw [← hProdReal]; ring
            _ ≤ D := hCut
      · intro i hi ho
        have hil : i < l.length := by
          simp only [List.length_append, List.length_singleton] at hi
          omega
        rw [hEqPrefix i hil]
        exact hGuard i hil ho
  have hNot : ν ∉ γ.erase ν := notMem_erase _ _
  have hParts : insert ν (γ.erase ν) = γ := insert_erase hν
  rw [← hParts, sum_powerset_insert hNot, ← sum_add_distrib]
  apply sum_nonpos
  intro T hT
  have hTγ : T ⊆ γ := (mem_powerset.mp hT).trans (erase_subset _ _)
  have hνT : ν ∉ T := fun h => hNot (mem_powerset.mp hT h)
  obtain ⟨hBack, hFwd⟩ := hPair hTγ hνT
  rw [card_insert_of_notMem hνT, pow_succ]
  by_cases hOld : A T
  · rw [ite_eq_left hOld]
    rcases Nat.even_or_odd T.card with hEven | hOdd
    · simp [hFwd hEven hOld, hEven.neg_one_pow]
    · rw [hOdd.neg_one_pow]
      split_ifs <;> norm_num
  · rw [ite_eq_right hOld, ite_eq_right (fun h => hOld (hBack h))]
    norm_num

/-- LEAF: EASY. Teräväinen, page 24, display 6.4 and Hypothesis 6.4 on page 22.
Reorder the finite lower sieve sum and transfer the absolute discrepancy budget on its support. -/
theorem leaf_981_weighted_transfer {K b : ℤ} {X : ℕ} {ρ σ E : ℝ}
    (hAmen : Amenable K b)
    (hIndicator :
      ∀ m : ℤ, let z := (X : ℝ) ^ (1 / σ)
        let D := (X : ℝ) ^ ρ
        let P := permitted981 K z
        (∑ d ∈ (moduli981 D z P).filter (fun d : ℕ => (d : ℤ) ∣ m),
          semilinearWeight false D z d) ≤ if ∀ p ∈ P, ¬ (p : ℤ) ∣ m then 1 else 0)
    (ω : ℕ → ℝ) (hω : ∀ n, 0 ≤ ω n)
    (hSem : HypSem K b X (fun n => (ω n : ℂ)) ρ σ E) :
    let z := (X : ℝ) ^ (1 / σ)
    let D := (X : ℝ) ^ ρ
    let P := permitted981 K z
    ((K : ℝ) / K.natAbs.totient * (∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n))) *
        (∑ d ∈ moduli981 D z P, semilinearWeight false D z d / d.totient) - E ≤
      ∑ n ∈ sieve65Sifted K b X z, ω n := by
  classical
  dsimp only
  let z := (X : ℝ) ^ (1 / σ)
  let D := (X : ℝ) ^ ρ
  let P := permitted981 K z
  let J := moduli981 D z P
  let lam := semilinearWeight false D z
  let B := (win X).filter fun n : ℕ => (K * n + b).toNat.Prime
  let pred (n : ℕ) : ℤ := K * n + b - 1
  let count (d : ℕ) : ℝ := ∑ n ∈ B.filter (fun n => (d : ℤ) ∣ pred n), ω n
  let M := (K : ℝ) / K.natAbs.totient * ∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)
  have hpPrime {p : ℕ} (hp : p ∈ P) : p.Prime := by
    simp only [P, permitted981, primes981, mem_filter] at hp
    exact hp.1.2.1
  have hPnot {p : ℕ} (hp : p ∈ P) : ¬ (p : ℤ) ∣ K := (mem_filter.mp hp).2
  have hCoprime {d : ℕ} (hd : d ∣ ∏ p ∈ P, p) : IsCoprime (d : ℤ) K := by
    apply isCoprime_of_primes
    intro p hpp hpd hpK
    have hProd : (p : ℤ) ∣ ∏ p ∈ P, (p : ℤ) := by
      rw [← Nat.cast_prod]
      exact Int.natCast_dvd_natCast.mpr ((Int.natCast_dvd_natCast.mp hpd).trans hd)
    exact hPnot (prime_dvd_prod (fun q hq => hpPrime hq) hpp hProd) hpK
  have hSub : J ⊆ (range (⌊D⌋₊ + 1)).filter
      (fun d : ℕ => SemilinearSupport false D z d ∧ IsCoprime (d : ℤ) K) := by
    intro d hd
    obtain ⟨hRange, hSupport, hDvd⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hRange, hSupport, hCoprime hDvd⟩
  let err := discSem K b X (fun n => (ω n : ℂ))
  have hRe (d : ℕ) : (err d).re = count d - M * (1 / (d.totient : ℝ)) := by
    simp only [err, discSem, Complex.sub_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, ← Complex.ofReal_div, Complex.re_sum, Complex.ofReal_re,
      count, B, pred, filter_filter, M]
    ring
  have hBudget : ∑ d ∈ J, ‖err d‖ ≤ E := (sum_le_sum_of_subset_of_nonneg hSub
    fun d _ _ => norm_nonneg (err d)).trans hSem
  have hTerm (d : ℕ) : M * (lam d / (d.totient : ℝ)) - lam d * count d ≤ ‖err d‖ := by
    calc
      _ = -(lam d * (err d).re) := by rw [hRe]; ring
      _ ≤ |lam d * (err d).re| := neg_le_abs _
      _ = |lam d| * |(err d).re| := abs_mul _ _
      _ ≤ 1 * ‖err d‖ := mul_le_mul (semilinearWeight_abs_le_one false D z d)
        (Complex.abs_re_le_norm _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hWeighted : M * (∑ d ∈ J, lam d / d.totient) - E ≤ ∑ d ∈ J, lam d * count d := by
    have h := (sum_le_sum (fun d (_ : d ∈ J) => hTerm d)).trans hBudget
    rw [sum_sub_distrib, ← mul_sum] at h
    linarith only [h]
  have hThree : (3 : ℤ) ∣ K := (show (3 : ℤ) ∣ (6 : ℤ) ^ 3 by norm_num).trans hAmen.2.1
  have hSift : sieve65Sifted K b X z =
      B.filter (fun n => ∀ p ∈ P, ¬ (p : ℤ) ∣ pred n) := by
    ext n
    simp only [sieve65Sifted, B, mem_filter, and_assoc, pred]
    constructor
    · rintro ⟨hn, _, hnp, hs⟩
      refine ⟨hn, hnp, ?_⟩
      intro p hp
      have hpK := hPnot hp
      simp only [P, permitted981, primes981, mem_filter, mem_range, Nat.lt_ceil] at hp
      have hp3 : p ≠ 3 := fun he => hpK (he ▸ hThree)
      exact hs p hp.1.2.1 hp.1.2.2 (by omega) hp.1.1
    · rintro ⟨hn, hnp, hs⟩
      refine ⟨hn, Int.pos_iff_toNat_pos.mpr hnp.pos, hnp, ?_⟩
      intro p hpp hp4 hp3 hpz hpd
      by_cases hpK : (p : ℤ) ∣ K
      · apply hAmen.2.2.2.1 p hpp hp4 (by omega) hpK
        have hDifference := dvd_sub hpd (dvd_mul_of_dvd_left hpK (n : ℤ))
        convert hDifference using 1
        ring
      · have hp : p ∈ P := by
          simp only [P, permitted981, primes981, mem_filter, mem_range, Nat.lt_ceil]
          exact ⟨⟨hpz, hpp, hp4⟩, hpK⟩
        exact hs p hp hpd
  have hMinorant : ∑ d ∈ J, lam d * count d ≤ ∑ n ∈ sieve65Sifted K b X z, ω n := by
    rw [hSift]
    simp only [count, sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_le_sum
    intro n hn
    calc
      _ = (∑ d ∈ J.filter (fun d : ℕ => (d : ℤ) ∣ pred n), lam d) * ω n := by
        simp only [sum_filter, sum_mul, ite_mul, zero_mul]
      _ ≤ (if ∀ p ∈ P, ¬ (p : ℤ) ∣ pred n then (1 : ℝ) else 0) * ω n :=
        mul_le_mul_of_nonneg_right (hIndicator (pred n)) (hω n)
      _ = _ := by split_ifs <;> simp
  exact hWeighted.trans hMinorant

/-- LEAF: HARD. CITED. The lower beta sieve main term in Teräväinen, page 24, display 6.4.
John Friedlander and Henryk Iwaniec, Opera de cribro, AMS Colloquium Publications 57,
2010, Theorems 11.12 and 11.20. The weighted application is Theorem 11.13. https://doi.org/10.1090/coll/057
Fix the dimension constant and parameters to obtain one threshold for all prime subsets.
For the strict book level take the floor of the level plus one. The divisor and prefix tests
are integer valued, and the ratio of logarithms tends to the same fixed sifting parameter. -/
theorem leaf_981_beta_main (ρ σ B c : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hs₁ : 1 < ρ * σ) (hs₂ : ρ * σ < 2) (hc : 0 < c) (hc₁ : c < 1) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ (p : ℝ) < (X : ℝ) ^ (1 / σ)) →
      (∀ w y : ℝ, 2 ≤ w → w ≤ y →
        (∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y),
          (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
          Real.sqrt (Real.log y / Real.log w) * (1 + B / Real.log w)) →
      c * (2 / scale981 σ * sieve65I₁ ρ σ) * volume981 P ≤
        ∑ d ∈ moduli981 ((X : ℝ) ^ ρ) ((X : ℝ) ^ (1 / σ)) P,
          semilinearWeight false ((X : ℝ) ^ ρ) ((X : ℝ) ^ (1 / σ)) d / d.totient := by
  sorry

/-- LEAF: HARD. The dimension one half condition for the sieve in Teräväinen, page 24.
The Mertens estimate for primes in the class three modulo four bounds the interval product.
An arbitrary subset only removes factors at least one.
Harold Davenport, Multiplicative Number Theory, second edition, Springer, 1980,
Chapter 4, the character sum in Dirichlet's theorem. https://doi.org/10.1007/978-1-4757-5927-3 -/
theorem leaf_981_dimension :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 3) →
        ∀ w y : ℝ, 2 ≤ w → w ≤ y →
          (∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y),
            (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
            Real.sqrt (Real.log y / Real.log w) * (1 + B / Real.log w) := by
  obtain ⟨B₀, hB₀, HB₀⟩ := leaf_mertens_chi4
  let χ : ℕ → ℝ := fun p => if p % 4 = 1 then 1 else if p % 4 = 3 then -1 else 0
  -- Partial summation gives a reciprocal-prime block estimate for the class three.
  have classEstimate {u y : ℝ} (hu : 2 ≤ u) (huy : u ≤ y) :
      (∑ p ∈ ((Ioc ⌊u⌋₊ ⌊y⌋₊).filter Nat.Prime).filter (fun p => p % 4 = 3), (1 : ℝ) / p) ≤
        (Real.log (Real.log y) - Real.log (Real.log u)) / 2 +
          (2 + B₀) / Real.log u := by
    let F := (Ioc ⌊u⌋₊ ⌊y⌋₊).filter Nat.Prime
    let S := F.filter fun p => p % 4 = 3
    let H (t : ℝ) := ∑ p ∈ Nat.primesLE ⌊t⌋₊, χ p * Real.log p / p
    let w (t : ℝ) := 1 / (t * Real.log t ^ 2)
    have hu₁ : 1 < u := by linarith
    have hy := hu.trans huy
    have hlu := Real.log_pos hu₁
    have hly : 0 < Real.log y := Real.log_pos (by linarith)
    have hwi : IntervalIntegrable w MeasureTheory.volume u y := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le huy]
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt : Real.log t ≠ 0 := (Real.log_pos (hu₁.trans_le ht.1)).ne'
      have hden := mul_ne_zero ht0 (pow_ne_zero 2 hlt)
      dsimp [w]
      fun_prop (disch := assumption)
    have hIntW : (∫ t in u..y, w t) = 1 / Real.log u - 1 / Real.log y := by
      have hDeriv (t : ℝ) (ht : t ∈ Set.uIcc u y) :
          HasDerivAt (fun t => -(Real.log t)⁻¹) (w t) t := by
        rw [Set.uIcc_of_le huy] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlt : Real.log t ≠ 0 := (Real.log_pos (hu₁.trans_le ht.1)).ne'
        convert ((Real.hasDerivAt_log ht0).inv hlt).neg using 1
        dsimp [w]
        field_simp
      simpa only [one_div, neg_sub_neg] using intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hwi
    have hInt :
        -(∫ t in u..y, H t / (t * Real.log t ^ 2)) ≤
          B₀ * (1 / Real.log u - 1 / Real.log y) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) huy
        (f := fun t => H t / (t * Real.log t ^ 2)) (g := fun t => B₀ * w t)
        (Filter.Eventually.of_forall fun t ht => by
          have ht₂ : 2 ≤ t := hu.trans ht.1.le
          have hpos : 0 < t * Real.log t ^ 2 := by
            have := Real.log_pos (by linarith : 1 < t)
            positivity
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
          exact (div_le_div_of_nonneg_right (HB₀ t ht₂) hpos.le).trans_eq (by dsimp [w]; ring))
        (hwi.const_mul B₀)
      rw [intervalIntegral.integral_const_mul, hIntW, Real.norm_eq_abs] at h
      exact (neg_le_abs _).trans h
    have hChi : -(∑ p ∈ F, χ p / p) ≤ 2 * B₀ / Real.log u := by
      rw [show (∑ p ∈ F, χ p / p) =
          H y / Real.log y - H u / Real.log u + ∫ t in u..y, H t / (t * Real.log t ^ 2) from
        abel_weighted χ hu huy]
      have huBound : H u / Real.log u ≤ B₀ / Real.log u :=
        div_le_div_of_nonneg_right ((le_abs_self _).trans (HB₀ u hu)) hlu.le
      have hyBound : - (H y / Real.log y) ≤ B₀ / Real.log y := by
        rw [← neg_div]
        exact div_le_div_of_nonneg_right ((neg_le_abs _).trans (HB₀ y hy)) hly.le
      simp only [div_eq_mul_inv] at hInt huBound hyBound ⊢
      linarith only [hInt, huBound, hyBound]
    have hAll := (le_abs_self _).trans (LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hu huy)
    have hSplit : 2 * (∑ p ∈ S, (1 : ℝ) / p) =
        (∑ p ∈ F, (1 : ℝ) / p) - ∑ p ∈ F, χ p / p := by
      simp only [S, sum_filter, mul_sum, ← sum_sub_distrib, χ]
      apply sum_congr rfl
      intro p hp
      have ⟨hpRange, hpPrime⟩ := mem_filter.mp hp
      have hp2 : 2 < p := lt_of_le_of_lt (Nat.le_floor hu) (mem_Ioc.mp hpRange).1
      have hOdd := Nat.odd_iff.mp (hpPrime.odd_of_ne_two (by omega))
      split_ifs <;> first | omega | ring
    change (∑ p ∈ S, (1 : ℝ) / p) ≤ _
    change (∑ p ∈ F, (1 : ℝ) / p) - _ ≤ _ at hAll
    simp only [div_eq_mul_inv] at hAll hChi hSplit ⊢
    linarith only [hAll, hChi, hSplit]
  let C : ℝ := 2 * (3 + B₀) + 12
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let B := (Real.exp (2 * C) - 1) / 2
  have hB : 0 ≤ B := div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by norm_num)
  refine ⟨B, hB, ?_⟩
  intro P hP w y hw hwy
  let S := P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < y)
  let u := max 2 (w - 1)
  have hu : 2 ≤ u := le_max_left _ _
  have huw : u ≤ w := max_le hw (by linarith)
  have huy := huw.trans hwy
  have hw2u : w ≤ 2 * u := by linarith [le_max_right (2 : ℝ) (w - 1)]
  have hLu := Real.log_pos (show 1 < u by linarith)
  have hLw := Real.log_pos (show 1 < w by linarith)
  have hLy := Real.log_pos (show 1 < y by linarith)
  have hLogTwo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLuTwo := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu
  have hLwHalf : (1 / 2 : ℝ) < Real.log w := hLogTwo.trans_le (Real.log_le_log (by norm_num) hw)
  have hLn : Real.log w ≤ Real.log 2 + Real.log u := by
    have h := Real.log_le_log (by linarith : 0 < w) hw2u
    rwa [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : u ≠ 0)] at h
  have hLn2 : Real.log w ≤ 2 * Real.log u := by linarith
  have huLog : 1 / Real.log u ≤ 2 / Real.log w := by
    rw [div_le_div_iff₀ hLu hLw, one_mul]
    exact hLn2
  have hLL : Real.log (Real.log w) - Real.log (Real.log u) ≤ 1 / Real.log u := by
    have hLnOne : Real.log w ≤ Real.log u + 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    calc
      _ = Real.log (Real.log w / Real.log u) := (Real.log_div hLw.ne' hLu.ne').symm
      _ ≤ Real.log w / Real.log u - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hLw hLu)
      _ ≤ (Real.log u + 1) / Real.log u - 1 :=
        sub_le_sub_right (div_le_div_of_nonneg_right hLnOne hLu.le) 1
      _ = _ := by field_simp; ring
  have hSPrime {p : ℕ} (hp : p ∈ S) : p.Prime ∧ p % 4 = 3 :=
    hP p (mem_filter.mp hp).1
  have hSClass : S ⊆ ((Ioc ⌊u⌋₊ ⌊y⌋₊).filter Nat.Prime).filter (fun p => p % 4 = 3) := by
    intro p hp
    obtain ⟨hPrime, hFour⟩ := hSPrime hp
    obtain ⟨_, hpw, hpy⟩ := mem_filter.mp hp
    have hp3 : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
    have hup : u < p := max_lt hp3 (by linarith)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith : 0 ≤ u)).mpr hup, Nat.le_floor hpy.le⟩,
      hPrime⟩, hFour⟩
  have hPrimes : (∑ p ∈ S, (1 : ℝ) / p) ≤
      (Real.log (Real.log y) - Real.log (Real.log w)) / 2 + 2 * (3 + B₀) / Real.log w := by
    have hBounds := (sum_le_sum_of_subset_of_nonneg hSClass
      (f := fun p : ℕ => (1 : ℝ) / p) fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg p)).trans (classEstimate hu huy)
    have hcor := mul_le_mul_of_nonneg_left huLog (show 0 ≤ 3 + B₀ by positivity)
    simp only [div_eq_mul_inv] at hcor hLL hBounds ⊢
    linarith only [hcor, hLL, hBounds, inv_nonneg.mpr hLu.le]
  have hCeils : ⌈w⌉₊ ≤ ⌈y⌉₊ := Nat.ceil_mono hwy
  have hSuffix : S ⊆ Ico ⌈w⌉₊ ⌈y⌉₊ := by
    intro p hp
    obtain ⟨_, hpw, hpy⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨Nat.ceil_le.mpr hpw, Nat.lt_ceil.mpr hpy⟩
  have hSumDiff : (∑ p ∈ S, ((1 : ℝ) / p - 1 / (p + 1))) ≤ 1 / w := by
    have hSum := sum_le_sum_of_subset_of_nonneg hSuffix
      (f := fun p : ℕ => (1 : ℝ) / p - 1 / (p + 1)) (fun p hp _ => by
        have hpw := (Nat.le_ceil w).trans (show (⌈w⌉₊ : ℝ) ≤ p by exact_mod_cast (mem_Ico.mp hp).1)
        have hp0 : (0 : ℝ) < p := by linarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hp0 (by linarith)))
    have hTel := sum_Ico_sub (fun p : ℕ => -(1 : ℝ) / p) hCeils
    simp only [Nat.cast_add, Nat.cast_one, neg_div, neg_sub_neg] at hTel
    calc
      _ ≤ ∑ p ∈ Ico ⌈w⌉₊ ⌈y⌉₊, ((1 : ℝ) / p - 1 / (p + 1)) := hSum
      _ = 1 / (⌈w⌉₊ : ℝ) - 1 / (⌈y⌉₊ : ℝ) := hTel
      _ ≤ 1 / (⌈w⌉₊ : ℝ) := sub_le_self _ (by positivity)
      _ ≤ 1 / w := one_div_le_one_div_of_le (by linarith) (Nat.le_ceil w)
  -- The logarithm of each inverse local factor differs from one over the prime
  -- by at most a telescoping correction.
  let f (p : ℕ) := (1 - 1 / ((p : ℝ) - 1))⁻¹
  have hPos {p : ℕ} (hp : p ∈ S) : 0 < f p := by
    have hp2 : (2 : ℝ) < p := by
      have := (hSPrime hp).2
      exact_mod_cast (show 2 < p by omega)
    unfold f
    rw [inv_pos, sub_pos, div_lt_one (by linarith)]
    linarith
  have hTerm {p : ℕ} (hp : p ∈ S) :
      Real.log (f p) ≤ (1 : ℝ) / p + 12 * (1 / p - 1 / (p + 1)) := by
    have hp3 : (3 : ℝ) ≤ p := by
      have := (hSPrime hp).2
      exact_mod_cast (show 3 ≤ p by omega)
    have hp0 : (0 : ℝ) < p := by linarith
    have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    calc
      _ ≤ f p - 1 := Real.log_le_sub_one_of_pos (hPos hp)
      _ = 1 / ((p : ℝ) - 2) := by
        dsimp only [f]
        have hDen : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
          field_simp [hp1.ne']
          ring
        rw [hDen, inv_div]
        field_simp [hp2.ne']
        ring
      _ = 1 / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
        field_simp [hp0.ne', hp2.ne']
        ring
      _ ≤ 1 / (p : ℝ) + 12 / ((p : ℝ) * ((p : ℝ) + 1)) := by
        apply add_le_add_right
        rw [div_le_div_iff₀ (mul_pos hp0 hp2) (by positivity)]
        nlinarith [mul_nonneg hp0.le (show 0 ≤ 10 * (p : ℝ) - 26 by linarith)]
      _ = _ := by
        field_simp [hp0.ne']
        ring
  have hwlog : Real.log w ≤ w := (Real.log_le_sub_one_of_pos (by linarith : 0 < w)).trans (by linarith)
  have hCorr : 12 / w ≤ 12 / Real.log w := div_le_div_of_nonneg_left (by norm_num) hLw hwlog
  have hTotal : (∑ p ∈ S, Real.log (f p)) ≤
      (Real.log (Real.log y) - Real.log (Real.log w)) / 2 + C / Real.log w := by
    calc
      _ ≤ ∑ p ∈ S, ((1 : ℝ) / p + 12 * (1 / p - 1 / (p + 1))) :=
        sum_le_sum fun p hp => hTerm hp
      _ = (∑ p ∈ S, (1 : ℝ) / p) + 12 * ∑ p ∈ S, ((1 : ℝ) / p - 1 / (p + 1)) := by
        rw [sum_add_distrib, mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hSumDiff (by norm_num : (0 : ℝ) ≤ 12)
        dsimp only [C]
        simp only [div_eq_mul_inv] at hPrimes hCorr h ⊢
        linarith only [hPrimes, hCorr, h]
  have hExpProd : (∏ p ∈ S, f p) = Real.exp (∑ p ∈ S, Real.log (f p)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun p hp => (Real.exp_log (hPos hp)).symm
  have hSqrt : Real.exp ((Real.log (Real.log y) - Real.log (Real.log w)) / 2) =
      Real.sqrt (Real.log y / Real.log w) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hLy hLw),
      Real.log_div hLy.ne' hLw.ne']
    congr 1
    ring
  have hExpCorr : Real.exp (C / Real.log w) ≤ 1 + B / Real.log w := by
    let t := 1 / (2 * Real.log w)
    have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
    have ht₁ : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * C))
      (sub_nonneg.mpr ht₁) ht₀ (show 1 - t + t = (1 : ℝ) by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    have htC : t * (2 * C) = C / Real.log w := by dsimp only [t]; ring
    rw [htC] at h
    exact h.trans_eq (by dsimp only [t, B]; ring)
  calc
    (∏ p ∈ S, f p) = Real.exp (∑ p ∈ S, Real.log (f p)) := hExpProd
    _ ≤ Real.exp ((Real.log (Real.log y) - Real.log (Real.log w)) / 2 + C / Real.log w) :=
      Real.exp_le_exp.mpr hTotal
    _ = Real.sqrt (Real.log y / Real.log w) * Real.exp (C / Real.log w) := by
      rw [Real.exp_add, hSqrt]
    _ ≤ _ := mul_le_mul_of_nonneg_left hExpCorr (Real.sqrt_nonneg _)

/-- LEAF: HARD. CITED. Teräväinen, page 25, the Euler product preceding display 6.5.
Jie Wu, Primes of the form p = 1 + m² + n² in short intervals, Proceedings of the American
Mathematical Society 126, 1998, pages 1 to 8, Proposition 1.
https://doi.org/10.1090/S0002-9939-98-04414-1
Use the base product with all primes in the class, including three. -/
theorem leaf_981_wu_volume (σ c : ℝ) (hσ : 0 < σ) (hc : 0 < c) (hc₁ : c < 1) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (sieve65Coefficient / 2 * scale981 σ) ≤
        Real.sqrt (Real.log X) * volume981 (primes981 ((X : ℝ) ^ (1 / σ))) := by
  sorry

/-- LEAF: EASY. Teräväinen, page 25, local factors preceding display 6.5.
When the cutoff exceeds the modulus, all primes dividing the modulus occur in the base product.
Removing them gives exactly the local correction, which is at least one with the totient ratio. -/
theorem leaf_981_local_product {K : ℤ} (hK : 0 < K) :
    (∀ z : ℝ, (K : ℝ) < z →
      ((K : ℝ) / K.natAbs.totient) * volume981 (permitted981 K z) =
        sieve65Local K * volume981 (primes981 z)) ∧ 1 ≤ sieve65Local K := by
  let R := K.natAbs.primeFactors.filter fun p => p % 4 = 3
  let Q := (K : ℝ) / K.natAbs.totient
  have hKn : (K.natAbs : ℤ) = K := Int.natAbs_of_nonneg hK.le
  have hKr : (K.natAbs : ℝ) = K := by
    simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hKn
  have hKnat : 0 < K.natAbs := by omega
  have hFactor {p : ℕ} (hp : p ∈ R) : 0 < 1 - 1 / ((p : ℝ) - 1) := by
    obtain ⟨hp, hp4⟩ := mem_filter.mp hp
    have hp2 : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by omega)
    have hDiff : 1 < (p : ℝ) - 1 := by linarith
    rw [sub_pos, div_lt_one (by positivity)]
    exact hDiff
  have hRpos : 0 < volume981 R := prod_pos fun p hp => hFactor hp
  have hV : sieve65Local K = Q * (volume981 R)⁻¹ := by
    unfold sieve65Local volume981
    rw [prod_inv_distrib]
  refine ⟨?_, ?_⟩
  · intro z hKz
    have hR : (primes981 z).filter (fun p : ℕ => (p : ℤ) ∣ K) = R := by
      ext p
      simp only [primes981, R, mem_filter, mem_range, Nat.lt_ceil, Nat.mem_primeFactors, Int.natCast_dvd]
      constructor
      · rintro ⟨⟨_, hp, hp4⟩, hpd⟩
        exact ⟨⟨hp, hpd, hKnat.ne'⟩, hp4⟩
      · rintro ⟨⟨hp, hpd, _⟩, hp4⟩
        have hpK : (p : ℝ) ≤ (K.natAbs : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hKnat hpd
        exact ⟨⟨hpK.trans_lt (by simpa only [hKr] using hKz), hp, hp4⟩, hpd⟩
    have hSplit : volume981 (permitted981 K z) * volume981 R = volume981 (primes981 z) := by
      unfold volume981 permitted981
      rw [← hR]
      exact prod_filter_not_mul_prod_filter _ _ _
    rw [hV, ← hSplit]
    change Q * volume981 (permitted981 K z) =
      Q * (volume981 R)⁻¹ * (volume981 (permitted981 K z) * volume981 R)
    field_simp [hRpos.ne']
  · have hφ : 0 < (K.natAbs.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hKnat
    have hQ : 1 ≤ Q := by
      change 1 ≤ (K : ℝ) / K.natAbs.totient
      rw [le_div_iff₀ hφ, one_mul, ← hKr]
      exact_mod_cast Nat.totient_le K.natAbs
    have hR₁ : volume981 R ≤ 1 := by
      unfold volume981
      apply Finset.prod_le_one₀
      · exact fun p hp => (hFactor hp).le
      · intro p hp
        have hp4 := (mem_filter.mp hp).2
        have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
        exact sub_le_self _ (div_nonneg zero_le_one (sub_nonneg.mpr hp1))
    have hInv : 1 ≤ (volume981 R)⁻¹ := by
      rw [← one_div, le_div_iff₀ hRpos, one_mul]
      exact hR₁
    rw [hV]
    simpa using mul_le_mul hQ hInv zero_le_one (zero_le_one.trans hQ)

/-- LEAF: EASY. Teräväinen, page 25, replacing the discrepancies and logarithms in display 6.5.
There is one threshold for the cutoff, the replacement of each logarithm in the weight,
and the normalized discrepancy bound. -/
theorem leaf_981_log_scales (A : ℕ) (σ c Cst ε : ℝ)
    (hσ : 0 < σ) (hc : 0 < c) (hc₁ : c < 1) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      2 ≤ X ∧
      Real.log X ^ A < (X : ℝ) ^ (1 / σ) ∧
      (∀ K : ℤ, 1 ≤ K → (K : ℝ) ≤ Real.log X ^ A → ∀ n ∈ win X,
        c ≤ Real.log X / Real.log ((K : ℝ) * n)) ∧
      Real.log X ^ ((3 : ℝ) / 2) * (|Cst| / Real.log X ^ 100) ≤ ε := by
  have hLogLimit : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 (0 : ℝ)) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hRatioLimit :
      Tendsto (fun t : ℝ => ((A : ℝ) * Real.log t + Real.log 2) / t) atTop (𝓝 (0 : ℝ)) := by
    simpa [add_mul, mul_assoc, div_eq_mul_inv] using
      (hLogLimit.const_mul (A : ℝ)).add
        (tendsto_inv_atTop_zero.const_mul (Real.log 2))
  have hLogTop : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hRatioTop := (hRatioLimit.comp hLogTop).eventually_lt_const
    (show 0 < (1 - c) / c from div_pos (sub_pos.mpr hc₁) hc)
  obtain ⟨Xratio, hRatio⟩ := eventually_atTop.mp hRatioTop
  obtain ⟨Xlog, hLargeLog⟩ := eventually_atTop.mp
    (hLogTop.eventually_ge_atTop (max (1 : ℝ) (|Cst| / ε)))
  have hCutTop : ∀ᶠ X : ℕ in atTop, Real.log X ^ A ≤ (X : ℝ) ^ (1 / (2 * σ)) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop).eventually
      (eventually_log_pow_le_rpow A (s := 1 / (2 * σ)) (by positivity))
  obtain ⟨Xcut, hCut⟩ := eventually_atTop.mp hCutTop
  refine ⟨max 2 (max Xratio (max Xlog Xcut)), ?_⟩
  intro X hX
  have hX₂ : 2 ≤ X := by omega
  have hXr : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hLog := hLargeLog X (by omega)
  have hL1 : 1 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hLog
  have hL0 : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hL1
  have hCut' : Real.log X ^ A < (X : ℝ) ^ (1 / σ) :=
    (hCut X (by omega)).trans_lt (Real.rpow_lt_rpow_of_exponent_lt hXr (by
      rw [show 1 / (2 * σ) = (1 / σ) / 2 by ring]
      linarith [show 0 < 1 / σ by positivity]))
  refine ⟨hX₂, hCut', ?_, ?_⟩
  · intro K hK hKlog n hn
    have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hKpos : 0 < (K : ℝ) := zero_lt_one.trans_le hKr
    have hnWin := mem_Ico.mp hn
    have hnr : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hnPos : (0 : ℝ) < n := zero_lt_one.trans hnr
    have hnUpper : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hnWin.2.le
    have hLprod : 0 < Real.log ((K : ℝ) * n) :=
      Real.log_pos (one_lt_mul_of_le_of_lt hKr hnr)
    have hKn := Real.log_le_log hKpos hKlog
    rw [Real.log_pow] at hKn
    have hN := Real.log_le_log hnPos hnUpper
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (zero_lt_one.trans hXr).ne'] at hN
    have hR :
        ((A : ℝ) * Real.log (Real.log (X : ℝ)) + Real.log 2) / Real.log (X : ℝ) <
          (1 - c) / c := hRatio X (by omega)
    rw [div_lt_div_iff₀ hL0 hc] at hR
    rw [le_div_iff₀ hLprod, Real.log_mul hKpos.ne' hnPos.ne']
    have hSum : Real.log (K : ℝ) + Real.log (n : ℝ) ≤
        (A : ℝ) * Real.log (Real.log (X : ℝ)) + Real.log 2 + Real.log X := by linarith
    have := mul_le_mul_of_nonneg_left hSum hc.le
    linarith only [this, hR]
  · have hAbs : |Cst| ≤ ε * Real.log (X : ℝ) := by
      have h := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hLog)
      linarith only [h]
    have hPower :
        Real.log (X : ℝ) ^ ((3 : ℝ) / 2) ≤ Real.log (X : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    calc
      _ ≤ Real.log (X : ℝ) ^ (2 : ℕ) * (|Cst| / Real.log X ^ 100) :=
        mul_le_mul_of_nonneg_right hPower (by positivity)
      _ = (Real.log (X : ℝ) ^ (2 : ℕ) * |Cst|) / Real.log X ^ 100 := by ring
      _ ≤ (Real.log (X : ℝ) ^ (2 : ℕ) * (ε * Real.log X)) / Real.log X ^ 100 := by
        gcongr
      _ = ε * Real.log (X : ℝ) ^ (3 : ℕ) / Real.log X ^ 100 := by ring
      _ ≤ ε := (div_le_iff₀ (pow_pos hL0 _)).2
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by decide)) hε.le)

/-- Teräväinen, pages 24 to 25, display 6.5.
CONDITIONAL on the beta sieve main term and Wu's Euler product estimate. -/
theorem recut981_P06_theorem65_lower (ρ₂ σ : ℝ) (hρlo : 1 / 3 < ρ₂) (hρhi : ρ₂ < 1 / 2)
    (hσlo : 3 < σ) (hσhi : σ < 4) (A : ℕ) (Cst η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ K b : ℤ,
      Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ A →
      ∀ ω : ℕ → ℝ, (∀ n, 0 ≤ ω n) →
      HypSem K b X (fun n => (ω n : ℂ)) ρ₂ σ
        (Cst * (∑ n ∈ win X, ω n) / Real.log X ^ 100) →
      (sieve65Coefficient * sieve65I₁ ρ₂ σ - η) * sieve65Local K * (∑ n ∈ win X, ω n) ≤
        Real.log X ^ ((3 : ℝ) / 2) *
          (∑ n ∈ sieve65Sifted K b X ((X : ℝ) ^ (1 / σ)), ω n) := by
  let H := sieve65Coefficient * sieve65I₁ ρ₂ σ
  by_cases hHη : H ≤ η
  · refine ⟨2, ?_⟩
    intro X hX K b hAmen _ _ _ ω hω _
    have hK : 0 < K := zero_lt_one.trans_le hAmen.1
    have hV : 0 ≤ sieve65Local K := zero_le_one.trans (leaf_981_local_product hK).2
    have hL : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hHη) hV)
      (sum_nonneg fun n _ => hω n)).trans
      (mul_nonneg (Real.rpow_nonneg hL _) (sum_nonneg fun n _ => hω n))
  have hH : 0 < H := hη.trans (lt_of_not_ge hHη)
  have hρ : 0 < ρ₂ := by linarith
  have hσ : 0 < σ := by linarith
  have hs₁ : 1 < ρ₂ * σ := by
    calc
      (1 : ℝ) = 1 / 3 * 3 := by norm_num
      _ < ρ₂ * 3 := mul_lt_mul_of_pos_right hρlo (by norm_num)
      _ < ρ₂ * σ := mul_lt_mul_of_pos_left hσlo hρ
  have hs₂ : ρ₂ * σ < 2 := by
    calc
      ρ₂ * σ < ρ₂ * 4 := mul_lt_mul_of_pos_left hσhi hρ
      _ < 1 / 2 * 4 := mul_lt_mul_of_pos_right hρhi (by norm_num)
      _ = 2 := by norm_num
  let loss := min (1 / 2 : ℝ) (η / (6 * H))
  let c := 1 - loss
  have hLoss : 0 < loss := lt_min (by norm_num) (by positivity)
  have hLoss₁ : loss ≤ 1 / 2 := min_le_left _ _
  have hc : 0 < c := by dsimp [c]; linarith
  have hc₁ : c < 1 := by dsimp [c]; linarith
  have hCoeff : H - η / 2 ≤ c ^ 3 * H := by
    have hBound := (le_div_iff₀ (by positivity : 0 < 6 * H)).1
      (min_le_right (1 / 2 : ℝ) (η / (6 * H)))
    have hCube : 1 - 3 * loss ≤ c ^ 3 := by
      dsimp only [c]
      nlinarith only [mul_nonneg (sq_nonneg loss) (show 0 ≤ 3 - loss by linarith)]
    have := mul_le_mul_of_nonneg_right hCube hH.le
    nlinarith only [this, hBound]
  obtain ⟨B, _, hDim⟩ := leaf_981_dimension
  obtain ⟨XB, hBeta⟩ := leaf_981_beta_main ρ₂ σ B c hρ hσ hs₁ hs₂ hc hc₁
  obtain ⟨XW, hWu⟩ := leaf_981_wu_volume σ c hσ hc hc₁
  obtain ⟨XL, hScale⟩ := leaf_981_log_scales A σ c Cst (η / 2) hσ hc hc₁ (by positivity)
  refine ⟨max XB (max XW XL), ?_⟩
  intro X hX K b hAmen _ _ hKlog ω hω hSem
  obtain ⟨hX2, hKcut, hLogRatio, hScaleErr⟩ := hScale X (by omega)
  let L := Real.log (X : ℝ)
  let z := (X : ℝ) ^ (1 / σ)
  let D := (X : ℝ) ^ ρ₂
  let P := permitted981 K z
  let V := sieve65Local K
  let Q := (K : ℝ) / K.natAbs.totient
  let M := ∑ n ∈ win X, ω n
  let T := ∑ n ∈ win X, ω n / Real.log ((K : ℝ) * n)
  let G := ∑ d ∈ moduli981 D z P, semilinearWeight false D z d / d.totient
  let E := Cst * M / L ^ 100
  let F := 2 / scale981 σ * sieve65I₁ ρ₂ σ
  let U := sieve65Coefficient / 2 * scale981 σ
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hL : 0 ≤ L := Real.log_nonneg hXr
  have hK : 0 < K := by have := hAmen.1; omega
  have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
  have hQ : 0 ≤ Q := div_nonneg hKreal.le (by positivity)
  have hM : 0 ≤ M := sum_nonneg fun n _ => hω n
  have hD : 1 ≤ D := Real.one_le_rpow hXr hρ.le
  have hzD : z ≤ D := Real.rpow_le_rpow_of_exponent_le hXr
    (by rw [div_le_iff₀ hσ]; linarith only [hs₁])
  have hP {p : ℕ} (hp : p ∈ P) : p.Prime ∧ p % 4 = 3 ∧ (p : ℝ) < z := by
    simp only [P, permitted981, primes981, mem_filter, mem_range, Nat.lt_ceil] at hp
    exact ⟨hp.1.2.1, hp.1.2.2, hp.1.1⟩
  obtain ⟨hLocalAt, hV⟩ := leaf_981_local_product hK
  have hLocal := hLocalAt z (hKlog.trans_lt hKcut)
  change Q * volume981 P = V * volume981 (primes981 z) at hLocal
  have hVI : 0 ≤ V := zero_le_one.trans hV
  have hFVolume : c * F * volume981 P ≤ G :=
    hBeta X (by omega) P
      (fun p hp => ⟨(hP hp).1, by have := (hP hp).2.1; omega, (hP hp).2.2⟩)
      (hDim P fun p hp => ⟨(hP hp).1, (hP hp).2.1⟩)
  have hUVolume : c * U ≤ Real.sqrt L * volume981 (primes981 z) := hWu X (by omega)
  have hScalePos : 0 < scale981 σ := by unfold scale981; positivity
  have hFU : F * U = H := by
    dsimp only [F, U, H]
    field_simp [hScalePos.ne']
  have hU : 0 < U := by
    dsimp only [U]
    have := leaf_P06_theorem65_coefficient
    positivity
  have hF : 0 < F := by
    by_contra! hn
    apply hH.not_ge
    rw [← hFU]
    exact mul_nonpos_of_nonpos_of_nonneg hn hU.le
  have hModel : c * M ≤ L * T := by
    dsimp only [M, T]
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro n hn
    calc
      c * ω n ≤ (L / Real.log ((K : ℝ) * n)) * ω n :=
        mul_le_mul_of_nonneg_right (hLogRatio K hAmen.1 hKlog n hn) (hω n)
      _ = L * (ω n / Real.log ((K : ℝ) * n)) := by ring
  have hCombined : c ^ 2 * H * V ≤ Real.sqrt L * Q * G := by
    calc
      c ^ 2 * H * V = (c * F * V) * (c * U) := by rw [← hFU]; ring
      _ ≤ (c * F * V) * (Real.sqrt L * volume981 (primes981 z)) :=
        mul_le_mul_of_nonneg_left hUVolume (by positivity)
      _ = Real.sqrt L * Q * (c * F * volume981 P) := by
        calc
          _ = Real.sqrt L * (c * F) * (V * volume981 (primes981 z)) := by ring
          _ = _ := by rw [← hLocal]; ring
      _ ≤ Real.sqrt L * Q * G := mul_le_mul_of_nonneg_left hFVolume (by positivity)
  have hCombined₀ : 0 ≤ Real.sqrt L * Q * G := (by positivity : 0 ≤ c ^ 2 * H * V).trans hCombined
  have hPower : Real.log (X : ℝ) ^ ((3 : ℝ) / 2) = L * Real.sqrt L := by
    change L ^ ((3 : ℝ) / 2) = L * Real.sqrt L
    calc
      L ^ ((3 : ℝ) / 2) = L ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = L * Real.sqrt L := by
        rw [Real.rpow_add_of_nonneg hL (by norm_num) (by norm_num),
          Real.rpow_one, Real.sqrt_eq_rpow]
  have hMain : c ^ 3 * H * V * M ≤ (L * Real.sqrt L) * ((Q * T) * G) := by
    calc
      _ = (c ^ 2 * H * V) * (c * M) := by ring
      _ ≤ (Real.sqrt L * Q * G) * (c * M) :=
        mul_le_mul_of_nonneg_right hCombined (by positivity)
      _ ≤ (Real.sqrt L * Q * G) * (L * T) :=
        mul_le_mul_of_nonneg_left hModel hCombined₀
      _ = _ := by ring
  have hError : (L * Real.sqrt L) * E ≤ (η / 2) * V * M := by
    have hAbs : Cst ≤ |Cst| := le_abs_self _
    have hLpow : 0 ≤ L ^ 100 := pow_nonneg hL _
    have hE : E ≤ (|Cst| / L ^ 100) * M := by
      calc
        E ≤ |Cst| * M / L ^ 100 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAbs hM) hLpow
        _ = _ := by ring
    rw [hPower] at hScaleErr
    calc
      _ ≤ (L * Real.sqrt L) * ((|Cst| / L ^ 100) * M) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = ((L * Real.sqrt L) * (|Cst| / L ^ 100)) * M := by ring
      _ ≤ (η / 2) * M := mul_le_mul_of_nonneg_right hScaleErr hM
      _ ≤ (η / 2) * V * M := by
        have := mul_le_mul_of_nonneg_left hV (show 0 ≤ η / 2 by positivity)
        exact mul_le_mul_of_nonneg_right (by simpa using this) hM
  have hTransfer : (Q * T) * G - E ≤ ∑ n ∈ sieve65Sifted K b X z, ω n :=
    leaf_981_weighted_transfer hAmen
      (leaf_981_lower_indicator D z P hD hzD fun p hp => ⟨(hP hp).1, (hP hp).2.2⟩)
      ω hω hSem
  rw [hPower]
  calc
    _ ≤ (c ^ 3 * H - η / 2) * V * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hCoeff]) hVI) hM
    _ = c ^ 3 * H * V * M - (η / 2) * V * M := by ring
    _ ≤ (L * Real.sqrt L) * ((Q * T) * G) - (L * Real.sqrt L) * E := sub_le_sub hMain hError
    _ = (L * Real.sqrt L) * ((Q * T) * G - E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTransfer (by positivity)

end LeanLab.Teravainen2016.P06
