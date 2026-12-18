/-
Kumchev and Liu 2007, P0088, arXiv 0801.0130. SPLIT of
`F2085.leaf_first_sum_F2085`, ROUTE BURST S98 burst-20261122, along the proof
of Lemma 3.4 on pages 11 and 12 with x = Y, y = H, (m, k) = (1, m):

* page 11, first display of the proof: Phi(k, z) opened by the Moebius
  function, `roughWeight_eq_moebius_sum_f1`, a proved copy of
  `Eq33RouteD.roughWeight_eq_moebius_sum_rh` of the staged file
  SPLIT_leaf_large_cutoff_right_half.lean, which this module cannot import.
* display 42: dyadic blocks d ~ D = 2^j with `Eq33RouteD.dyadic_partition` and
  the Cauchy inequality `Eq33RouteD.dyadic_mean_square_le`, at the cost of
  the square of the number of blocks, with A + 2 in the block leaves. Proved.
* Case 1, D at most L^B, Lemma 3.1: LEAF `leaf_case1_F2085`.
* Case 2, L^B below D at most V = H Y^(-1/2) L^(-B), Lemma 3.2: LEAF
  `leaf_case2_F2085`.
* Case 3, D above V, Lemma 3.3 then Lemma 3.2: LEAF `leaf_case3_F2085`.

The case leaves keep the t window Y/4 to Y, which is the two windows x to 2x
of the paper with x = Y/4 and x = Y/2; the boundary V is H Y^(-1/2) L^(-B),
within a factor 2 of the paper's y x^(-1/2) L^(-B) for both, a constant
absorbed by B in Lemma 3.2 and in the choice of V in Case 3.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_rough_a23_hyp_F2085
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace LeanLab.KumchevLiu2007.F2085

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Task628
open scoped BigOperators Topology ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- P0088 page 11, first display of the proof of Lemma 3.4, for one k: for a
positive integer k, Phi(k, z) is the sum of the Moebius function over the
divisors d of k all of whose prime factors are below z. -/
theorem roughWeight_eq_moebius_sum_f1 (z : ℝ) (k : ℕ) (hk : 0 < k) :
    roughWeight z k =
      ∑ d ∈ k.divisors.filter (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
  set P : Finset ℕ := k.primeFactors.filter (fun p : ℕ => (p : ℝ) < z) with hP
  set r : ℕ := ∏ p ∈ P, p with hr
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hrk : r ∣ k :=
    Finset.prod_primes_dvd k (fun p hp => (hPprime p hp).prime)
      (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  have hr0 : r ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hPprime p hp).ne_zero)
  have hmemP : ∀ p : ℕ, p.Prime → p ∣ r → p ∈ P := by
    intro p hp hpr
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpr
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp (hPprime q hq)).mp hpq
    rw [this]; exact hq
  have hsub : r.divisors ⊆
      k.divisors.filter (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) := by
    intro d hd
    have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdr.trans hrk, hk.ne'⟩, ?_⟩
    intro p hp hpd
    exact (Finset.mem_filter.mp (hmemP p hp (hpd.trans hdr))).2
  have hstep1 : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
      ∑ d ∈ k.divisors.filter (fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    apply Finset.sum_subset hsub
    intro d hd hnd
    obtain ⟨hdk, hsm⟩ := Finset.mem_filter.mp hd
    by_contra hne
    have hmu : ArithmeticFunction.moebius d ≠ 0 := by
      intro h0; apply hne; rw [h0]; simp
    have hsq : Squarefree d := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu
    have hdr : d ∣ r := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      refine Finset.mem_filter.mpr ⟨?_, hsm p hpp hpd⟩
      exact Nat.mem_primeFactors.mpr ⟨hpp, hpd.trans (Nat.dvd_of_mem_divisors hdk), hk.ne'⟩
    exact hnd (Nat.mem_divisors.mpr ⟨hdr, hr0⟩)
  have hstep2 : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
      if r = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℂ => f r)
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.intCoe_apply] at h
    exact h
  rw [← hstep1, hstep2]
  unfold roughWeight
  have hiff : (∀ p : ℕ, p.Prime → p ∣ k → z ≤ (p : ℝ)) ↔ r = 1 := by
    constructor
    · intro h
      have hPe : P = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        have := h p (Nat.prime_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp1)
        linarith
      rw [hr, hPe, Finset.prod_empty]
    · intro h p hp hpk
      by_contra hlt
      push Not at hlt
      have hpP : p ∈ P :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne'⟩, hlt⟩
      have hpr : p ∣ r := Finset.dvd_prod_of_mem _ hpP
      rw [h] at hpr
      exact hp.one_lt.ne' (Nat.dvd_one.mp hpr)
  by_cases hc : ∀ p : ℕ, p.Prime → p ∣ k → z ≤ (p : ℝ)
  · have h1 : r = 1 := hiff.mp hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true h1)]
  · have h1 : ¬ r = 1 := fun h => hc (hiff.mpr h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false h1)]

end LeanLab.KumchevLiu2007.F2085
