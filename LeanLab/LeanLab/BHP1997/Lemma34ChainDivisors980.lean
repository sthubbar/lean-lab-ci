/-
P0069 page 50. Regrouping of constant-cutoff terms at every iteration depth.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34StoppedIteration980
import LeanLab.BHP1997.Lemma34Iteration980
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace LeanLab.BHP1997.DecompC165d

open scoped BigOperators

/-- Group the finite subsets of positive cardinality by their largest element.
This supplies the ordering of the decreasing prime chain on P0069 page 50. -/
theorem l34s_sum_subsets_by_max {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    (s : Finset α) (j : ℕ) (f : Finset α → M) :
    (∑ T ∈ s.powersetCard (j + 1), f T) =
      ∑ p ∈ s, ∑ T ∈ (s.filter (· < p)).powersetCard j, f (insert p T) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp [Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset α).card < j + 1)]
  | insert p s hs ih =>
      have hp : p ∉ s := fun hm => lt_irrefl p (hs p hm)
      have hdis : Disjoint (s.powersetCard (j + 1)) ((s.powersetCard j).image (insert p)) := by
        refine Finset.disjoint_left.mpr fun T hT hT' => ?_
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT'
        exact hp ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self ..))
      have hmap : ∀ U ∈ s.powersetCard j, ∀ V ∈ s.powersetCard j,
          insert p U = insert p V → U = V := by
        intro U hU V hV he
        have hU' : p ∉ U := fun hh => hp ((Finset.mem_powersetCard.mp hU).1 hh)
        have hV' : p ∉ V := fun hh => hp ((Finset.mem_powersetCard.mp hV).1 hh)
        simpa only [Finset.erase_insert hU', Finset.erase_insert hV'] using
          congrArg (fun T : Finset α => T.erase p) he
      rw [Finset.powersetCard_succ_insert hp, Finset.sum_union hdis, Finset.sum_image hmap,
        ih, Finset.sum_insert hp]
      have htop : (insert p s).filter (· < p) = s := by
        rw [Finset.filter_insert, ite_eq_right (lt_irrefl p)]
        exact Finset.filter_eq_self.mpr hs
      rw [htop, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.filter_insert, ite_eq_right (not_lt.mpr (hs q hq).le)]

/-- At a constant rough cutoff, each decreasing prime chain contributes once as its underlying
set of primes, provided its product is below the threshold. P0069 page 50. -/
theorem l34s_chain_as_subsets (w Z : ℝ) (ψ : ℕ → ℝ) (j k m : ℕ) (z : ℝ)
    (hm : m ≠ 0) :
    l34sChainSum w Z (fun _ r _ => ψ r) j k m z =
      ∑ T ∈ (m.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)).powersetCard j,
        if ((k * ∏ p ∈ T, p : ℕ) : ℝ) < Z then ψ (m / ∏ p ∈ T, p) else 0 := by
  classical
  induction j generalizing k m z with
  | zero => simp [l34sChainSum]
  | succ j ih =>
      rw [l34sChainSum]
      by_cases hk : (k : ℝ) < Z
      · rw [ite_eq_left hk, l34s_sum_subsets_by_max]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨hpm, hwp, hpz⟩ := Finset.mem_filter.mp hp
        obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hpm
        have hmdiv : m / p ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hpd).mpr ⟨hm, hprime.ne_zero⟩
        have hfac : m.primeFactors = {p} ∪ (m / p).primeFactors := by
          calc
            m.primeFactors = (p * (m / p)).primeFactors := by rw [Nat.mul_div_cancel' hpd]
            _ = {p} ∪ (m / p).primeFactors := by
              rw [Nat.primeFactors_mul hprime.ne_zero hmdiv, hprime.primeFactors]
        have hfilter :
            ((m / p).primeFactors.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < p)) =
              (m.primeFactors.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z)).filter (· < p) := by
          ext q
          rw [hfac]
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Nat.cast_lt]
          constructor
          · rintro ⟨hq, hwq, hqp⟩
            have hqz : (q : ℝ) < z := (Nat.cast_lt.mpr hqp).trans hpz
            exact ⟨⟨Or.inr hq, hwq, hqz⟩, hqp⟩
          · rintro ⟨⟨hq | hq, hwq, _⟩, hqp⟩
            · exact (lt_irrefl p (hq ▸ hqp)).elim
            · exact ⟨hq, hwq, hqp⟩
        rw [ih (k * p) (m / p) p hmdiv, hfilter]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hpT : p ∉ T := fun h =>
          (lt_irrefl p) ((Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 h)).2)
        simp only [Finset.prod_insert hpT, Nat.div_div_eq_div_mul, mul_assoc]
      · rw [ite_eq_right hk]
        symm
        refine Finset.sum_eq_zero fun T hT => ?_
        have hprod : 1 ≤ ∏ p ∈ T, p := Finset.one_le_prod fun p hp =>
          (Nat.mem_primeFactors.mp
            (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 hp)).1).1.one_le
        have hkT : k ≤ k * ∏ p ∈ T, p := by
          simpa only [mul_one] using Nat.mul_le_mul_left k hprod
        have hle : Z ≤ ((k * ∏ p ∈ T, p : ℕ) : ℝ) :=
          (le_of_not_gt hk).trans (by exact_mod_cast hkT)
        exact ite_eq_right (not_lt.mpr hle)

/-- A product of distinct primes uniquely determines the continuing prime chain.
The constant-cutoff sum can therefore be indexed by the divisor given by that product.
P0069 page 50. -/
theorem l34s_chain_as_divisors (w Z : ℝ) (ψ : ℕ → ℝ) (j k m : ℕ) (z : ℝ)
    (hm : m ≠ 0) :
    l34sChainSum w Z (fun _ r _ => ψ r) j k m z =
      ∑ d ∈ m.divisors.filter (fun d : ℕ => d.primeFactors.card = j ∧
        (∀ p ∈ d.primeFactors, w ≤ (p : ℝ) ∧ (p : ℝ) < z) ∧
        (∏ p ∈ d.primeFactors, p) = d ∧ ((k * d : ℕ) : ℝ) < Z), ψ (m / d) := by
  classical
  rw [l34s_chain_as_subsets w Z ψ j k m z hm, ← Finset.sum_filter]
  let S := m.primeFactors.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)
  have hpT (T : Finset ℕ) (hT : T ∈ S.powersetCard j) :
      (∏ p ∈ T, p).primeFactors = T := by
    refine Nat.primeFactors_prod fun p hp => ?_
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 hp)).1).1
  refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p) Nat.primeFactors ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hT, hkT⟩ := Finset.mem_filter.mp hT
    have hsub : T ⊆ m.primeFactors := fun p hp =>
      (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 hp)).1
    have hdv : (∏ p ∈ T, p) ∣ m :=
      (Finset.prod_dvd_prod_of_subset T m.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd m)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, hm⟩, ?_⟩
    rw [hpT T hT]
    exact ⟨(Finset.mem_powersetCard.mp hT).2,
      fun p hp => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 hp)).2, rfl, hkT⟩
  · intro d hd
    obtain ⟨hdd, hcard, hcut, hprod, hk⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hcard⟩, ?_⟩
    · intro p hp
      exact Finset.mem_filter.mpr
        ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hdd) hm hp, hcut p hp⟩
    · rw [hprod]
      exact hk
  · intro T hT
    exact hpT T (Finset.mem_filter.mp hT).1
  · intro d hd
    exact (Finset.mem_filter.mp hd).2.2.2.1
  · intro T hT
    rfl

/-- Regroup all constant-cutoff terms at one depth by the product of the starting index
and the selected distinct primes. P0069 page 50. -/
theorem l34s_chain_convolution (w Z : ℝ) (j m : ℕ) (F : ℕ → Prop)
    [DecidablePred F] (a ψ : ℕ → ℝ) :
    let Q (d : ℕ) := d.primeFactors.card = j ∧
      (∀ p ∈ d.primeFactors, w ≤ (p : ℝ) ∧ (p : ℝ) < Z) ∧
      (∏ p ∈ d.primeFactors, p) = d ∧ (d : ℝ) < Z
    (∑ n ∈ m.divisors.filter F, a n *
      l34sChainSum w Z (fun _ r _ => ψ r) j 1 (m / n) Z) =
      ∑ k ∈ m.divisors, (∑ n ∈ k.divisors, if F n ∧ Q (k / n) then a n else 0) * ψ (m / k) := by
  classical
  intro Q
  let f (n d r : ℕ) := (if F n ∧ Q d then a n else 0) * ψ r
  calc
    _ = ∑ n ∈ m.divisors, ∑ d ∈ (m / n).divisors, f n d (m / n / d) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hnd, hm⟩ := Nat.mem_divisors.mp hn
      have hmdiv := (Nat.div_ne_zero_iff_of_dvd hnd).mpr ⟨hm, (Nat.pos_of_mem_divisors hn).ne'⟩
      by_cases hF : F n
      · rw [ite_eq_left hF, l34s_chain_as_divisors w Z ψ j 1 (m / n) Z hmdiv,
          Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hQ : Q d <;> dsimp only [Q] at hQ <;> simp [f, hF, Q, hQ]
      · simp [f, hF]
    _ = _ := by
      simpa only [f, Finset.sum_mul] using l34s_reassociate_divisors m f

end LeanLab.BHP1997.DecompC165d
