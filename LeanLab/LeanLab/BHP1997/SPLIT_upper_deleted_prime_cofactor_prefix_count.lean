/-
Proof of `upper_self_scaled_deleted_prime_cofactor_prefix_count` of
SPLIT_upper_self_scaled_deleted_prime_cofactor, with the interval PNT as an explicit input.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The prime cofactor part of the
deleted terms counts m = p1 p2 p3 p4, four distinct primes, m^c1 ≤ p3 < p2 < p1 < m^c4, p3 < p4,
exponent triple in the deleted set. The paper says only "from the prime number theorem".
The chain of centres, each named explicitly below, with P the primes up to t:
  S   the unit's arithmetic prefix sum over m,
  N   the sum over p1, p2, p3 in P of the number of admissible primes p4,
  T3  the sum over p1, p2, p3 in P of the inner integral s219fInner,
  T2  the sum over p1, p2 of the integral of s219fInner du3 / log u3,
  T1  the sum over p1 of the double integral,
  I4  the triple integral of s219fInner du1 du2 du3 / (log u1 log u2 log u3),
  d1 times the integral of 1 / log from Y to t.
Leaf 1 MEDIUM: S = N, finite combinatorics, exact.
Leaf 2 HARD: for one prime triple, the count of p4 is s219fInner up to
  C (t / (p1 p2 p3)) (log x)^(-A). The error is in summable form.
Lemma 3, PROVED here: the weights t / (p1 p2 p3) over all prime triples up to t sum to at most
  Y (log x)^3, by the harmonic sum.
Leaves 4, 5, 6: T3 to T2, T2 to T1, T1 to I4. Replace one prime measure at a time
with logarithmic measure on intervals, and account for the finitely many boundary points.
Leaf 7 HARD: I4 = d1 times the integral of 1 / log, the change of variables u_i = m^(a_i).
Assembly, PROVED here with no open goal of its own: Leaf 1 rewrites S, Leaf 2 at exponent A + 3
summed over all triples against Lemma 3 gives N to T3 with the loss (log x)^3 absorbed, then the
triangle inequality through T3, T2, T1, I4 and Leaf 7.

AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import Mathlib.MeasureTheory.Integral.Pi
import LeanLab.BHP1997.Upper312PrimeCofactorCV
import LeanLab.BHP1997.DecompF9758

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- Recover the product from the three nested divisions. -/
private lemma s219f_prod_recover {m p1 p2 p3 : ℕ} (h1 : p1 ∣ m) (h2 : p2 ∣ m / p1)
    (h3 : p3 ∣ m / p1 / p2) : p1 * p2 * p3 * (m / p1 / p2 / p3) = m := by
  have hdvd : p1 * p2 * p3 ∣ m := by
    refine ⟨m / p1 / p2 / p3, ?_⟩
    calc m = m / p1 * p1 := (Nat.div_mul_cancel h1).symm
      _ = (m / p1 / p2 * p2) * p1 := by rw [Nat.div_mul_cancel h2]
      _ = ((m / p1 / p2 / p3 * p3) * p2) * p1 := by rw [Nat.div_mul_cancel h3]
      _ = p1 * p2 * p3 * (m / p1 / p2 / p3) := by ring
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← mul_assoc]
  exact Nat.mul_div_cancel' hdvd

/-- The sifting indicator at a prime argument. -/
private lemma s219f_upperRough_prime (p4 : ℕ) (w : ℝ) (hp4 : p4.Prime) :
    upperRough p4 w = if w ≤ (p4 : ℝ) then 1 else 0 := by
  unfold upperRough
  rw [Nat.Prime.primeFactors hp4]
  simp

/-- The triple sum of a 0-1 weight is the cardinality of the nested sigma of the
nonzero triples. -/
private lemma s219f_triple_sum_to_card
    (A1 : ℕ → Finset ℕ) (A2 : ℕ → ℕ → Finset ℕ) (A3 : ℕ → ℕ → ℕ → Finset ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℝ) (m : ℕ)
    (hg : ∀ p1 p2 p3, g m p1 p2 p3 = 0 ∨ g m p1 p2 p3 = 1) :
    (∑ p1 ∈ A1 m, ∑ p2 ∈ A2 m p1, ∑ p3 ∈ A3 m p1 p2, g m p1 p2 p3)
      = (((A1 m).sigma (fun p1 => (A2 m p1).sigma (fun p2 =>
            (A3 m p1 p2).filter (fun p3 => g m p1 p2 p3 ≠ 0)))).card : ℝ) := by
  have key : ((A1 m).sigma (fun p1 => (A2 m p1).sigma (fun p2 =>
        (A3 m p1 p2).filter (fun p3 => g m p1 p2 p3 ≠ 0)))).card
      = ∑ p1 ∈ A1 m, ∑ p2 ∈ A2 m p1,
          ((A3 m p1 p2).filter (fun p3 => g m p1 p2 p3 ≠ 0)).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun p1 _ => Finset.card_sigma _ _)
  rw [key]
  push_cast
  refine Finset.sum_congr rfl (fun p1 _ => Finset.sum_congr rfl (fun p2 _ => ?_))
  rw [← Finset.sum_boole (fun p3 => g m p1 p2 p3 ≠ 0) (A3 m p1 p2)]
  exact Finset.sum_congr rfl (fun p3 _ => by rcases hg p1 p2 p3 with h | h <;> simp [h])

/-- The outer reindexing. -/
private lemma s219f_sum_to_card (R : Finset ℕ)
    (A1 : ℕ → Finset ℕ) (A2 : ℕ → ℕ → Finset ℕ) (A3 : ℕ → ℕ → ℕ → Finset ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℝ) (ind : ℕ → ℝ)
    (hg : ∀ m p1 p2 p3, g m p1 p2 p3 = 0 ∨ g m p1 p2 p3 = 1)
    (hi : ∀ m, ind m = 0 ∨ ind m = 1) :
    (∑ m ∈ R, (∑ p1 ∈ A1 m, ∑ p2 ∈ A2 m p1, ∑ p3 ∈ A3 m p1 p2, g m p1 p2 p3) * ind m)
      = (((R.filter (fun m => ind m ≠ 0)).sigma (fun m =>
          (A1 m).sigma (fun p1 => (A2 m p1).sigma (fun p2 =>
            (A3 m p1 p2).filter (fun p3 => g m p1 p2 p3 ≠ 0))))).card : ℝ) := by
  simp_rw [fun m => s219f_triple_sum_to_card A1 A2 A3 g m (hg m)]
  have hmul : ∀ m, (((A1 m).sigma (fun p1 => (A2 m p1).sigma (fun p2 =>
        (A3 m p1 p2).filter (fun p3 => g m p1 p2 p3 ≠ 0)))).card : ℝ) * ind m
      = if ind m ≠ 0 then (((A1 m).sigma (fun p1 => (A2 m p1).sigma (fun p2 =>
        (A3 m p1 p2).filter (fun p3 => g m p1 p2 p3 ≠ 0)))).card : ℝ) else 0 := by
    intro m
    rcases hi m with h | h
    · simp [h]
    · simp [h]
  simp_rw [hmul]
  rw [← Finset.sum_filter]
  rw [Finset.card_sigma]
  push_cast
  rfl


/-- LEAF: the reindexing of the prime cofactor sum, P0069 page 53, m = p1 p2 p3 p4. MEDIUM,
finite combinatorics, for Codex: the unit's sum over m of the triple sum over prime factors
equals the sum over triples of primes up to t of the number of primes p4 up to t, different from
p1 and p2, with (p1, p2, p3, p4) in s219fAdm. The map is m = p1 p2 p3 p4. A term of the unit is
1 exactly when the cofactor p4 = m / p1 / p2 / p3 is prime, p4 ≥ p3 by upperRough, and m has no
repeated prime ≥ m^c1, which excludes p4 among p1, p2, p3; the lower bounds m^c1 ≤ p1, p2 follow
from p3 < p2 < p1. Exact identity, no error term.
Non-vacuity: any x > 0 and t = x^(11/20 + ε). -/
theorem s219f_prefix_sum_eq_quadruple_count {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (x t : ℝ) (hx : 0 < x)
    (ht1 : x ^ (11 / 20 + ε) ≤ t) (ht2 : t ≤ 2 * x ^ (11 / 20 + ε)) :
    ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
              ((∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                         (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) =
      (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
            s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ)) := by

  classical
  let c1 : ℝ := upperC1 ε
  let c4 : ℝ := upperC4 ε
  let Y : ℝ := x ^ (11 / 20 + ε)
  let N : ℕ := ⌊t⌋₊
  let Pr : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  let A1 : ℕ → Finset ℕ := fun m =>
    m.primeFactors.filter (fun p : ℕ => (m : ℝ) ^ c1 ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ c4)
  let A2 : ℕ → ℕ → Finset ℕ := fun m p1 =>
    (m / p1).primeFactors.filter (fun p : ℕ => (m : ℝ) ^ c1 ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))
  let A3 : ℕ → ℕ → ℕ → Finset ℕ := fun m p1 p2 =>
    (m / p1 / p2).primeFactors.filter (fun p : ℕ => (m : ℝ) ^ c1 ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ))
  let g : ℕ → ℕ → ℕ → ℕ → ℝ := fun m p1 p2 p3 =>
    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ)) (Real.log p2 / Real.log (m : ℝ))
        (Real.log p3 / Real.log (m : ℝ)) ∧ (m / p1 / p2 / p3).Prime
      then upperRough (m / p1 / p2 / p3) p3 else 0
  let ind : ℕ → ℝ := fun m =>
    if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ c1 then 1 else 0
  let R : Finset ℕ := (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)
  let S : Finset ((_ : ℕ) × (_ : ℕ) × (_ : ℕ) × ℕ) :=
    (R.filter (fun m => ind m ≠ 0)).sigma (fun m =>
      (A1 m).sigma (fun p1 => (A2 m p1).sigma (fun p2 =>
        (A3 m p1 p2).filter (fun p3 => g m p1 p2 p3 ≠ 0))))
  let T : Finset ((_ : ℕ) × (_ : ℕ) × (_ : ℕ) × ℕ) :=
    Pr.sigma (fun p1 => Pr.sigma (fun p2 => Pr.sigma (fun p3 =>
      Pr.filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
        s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ)))))
  change (∑ m ∈ R, (∑ p1 ∈ A1 m, ∑ p2 ∈ A2 m p1, ∑ p3 ∈ A3 m p1 p2, g m p1 p2 p3) * ind m) = _
  have hi : ∀ m, ind m = 0 ∨ ind m = 1 := by
    intro m
    by_cases h : ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ c1
    · right; simp only [ind]; rw [ite_eq_left h]
    · left; simp only [ind]; rw [ite_eq_right h]
  have hg : ∀ m p1 p2 p3, g m p1 p2 p3 = 0 ∨ g m p1 p2 p3 = 1 := by
    intro m p1 p2 p3
    by_cases h : ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
        (m / p1 / p2 / p3).Prime
    · by_cases h2 : ∀ p ∈ (m / p1 / p2 / p3).primeFactors, (p3 : ℝ) ≤ (p : ℝ)
      · right; simp only [g]; rw [ite_eq_left h]; unfold upperRough; rw [ite_eq_left h2]
      · left; simp only [g]; rw [ite_eq_left h]; unfold upperRough; rw [ite_eq_right h2]
    · left
      simp only [g]
      rw [ite_eq_right h]
  have hbij : S.card = T.card := by
    refine Finset.card_bij
      (fun a _ => ⟨a.2.1, ⟨a.2.2.1, ⟨a.2.2.2, a.1 / a.2.1 / a.2.2.1 / a.2.2.2⟩⟩⟩) ?_ ?_ ?_
    · rintro ⟨m, p1, p2, p3⟩ ha
      simp only [S, Finset.mem_sigma, Finset.mem_filter] at ha
      obtain ⟨⟨hmR, hind0⟩, hp1A, hp2A, hp3A, hg0⟩ := ha
      simp only [R, Finset.mem_filter, rightInterval, Finset.mem_Ioc] at hmR
      obtain ⟨⟨hmY, hm2⟩, hmt⟩ := hmR
      have hm0 : 0 < m := by omega
      have hp1mem : p1 ∈ m.primeFactors := (Finset.mem_filter.mp hp1A).1
      obtain ⟨hc1p1, hp1c4⟩ := (Finset.mem_filter.mp hp1A).2
      have hp2mem : p2 ∈ (m / p1).primeFactors := (Finset.mem_filter.mp hp2A).1
      obtain ⟨hc1p2, hp2p1⟩ := (Finset.mem_filter.mp hp2A).2
      have hp3mem : p3 ∈ (m / p1 / p2).primeFactors := (Finset.mem_filter.mp hp3A).1
      obtain ⟨hc1p3, hp3p2⟩ := (Finset.mem_filter.mp hp3A).2
      obtain ⟨hp1prime, hp1dvd, hmne⟩ := Nat.mem_primeFactors.mp hp1mem
      obtain ⟨hp2prime, hp2dvd, _⟩ := Nat.mem_primeFactors.mp hp2mem
      obtain ⟨hp3prime, hp3dvd, _⟩ := Nat.mem_primeFactors.mp hp3mem
      set p4 : ℕ := m / p1 / p2 / p3 with hp4def
      have hprod : p1 * p2 * p3 * p4 = m := by
        rw [hp4def]; exact s219f_prod_recover hp1dvd hp2dvd hp3dvd
      have hcast : (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) * (p4 : ℝ) = (m : ℝ) := by
        have h : ((p1 * p2 * p3 * p4 : ℕ) : ℝ) = (m : ℝ) := by rw [hprod]
        simpa only [Nat.cast_mul] using h
      have hYm : x ^ (11 / 20 + ε) < (m : ℝ) := by
        have h1 := Nat.lt_floor_add_one (x ^ (11 / 20 + ε))
        have h2 : ((⌊x ^ (11 / 20 + ε)⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hmY
        push_cast at h2
        linarith
      have hGood : ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ c1 := by
        by_contra hcon
        simp only [ind] at hind0
        rw [ite_eq_right hcon] at hind0
        exact hind0 rfl
      have hgcond : ¬ upperPrimeCovered ε (Real.log (p1 : ℝ) / Real.log (m : ℝ))
          (Real.log (p2 : ℝ) / Real.log (m : ℝ)) (Real.log (p3 : ℝ) / Real.log (m : ℝ)) ∧
          (m / p1 / p2 / p3).Prime := by
        by_contra hc
        simp only [g] at hg0
        rw [ite_eq_right hc] at hg0
        exact hg0 rfl
      have hnotcov := hgcond.1
      have hp4prime : p4.Prime := hgcond.2
      have hrough : ∀ p ∈ p4.primeFactors, (p3 : ℝ) ≤ (p : ℝ) := by
        by_contra hc
        simp only [g] at hg0
        rw [ite_eq_left hgcond] at hg0
        unfold upperRough at hg0
        rw [ite_eq_right hc] at hg0
        exact absurd hg0 (by norm_num)
      have hp4mem : p4 ∈ p4.primeFactors := by
        rw [Nat.Prime.primeFactors hp4prime]; simp
      have hp3p4le : (p3 : ℝ) ≤ (p4 : ℝ) := hrough p4 hp4mem
      have hp2dvdm : p2 ∣ m := by
        obtain ⟨k, hk⟩ := hp2dvd
        exact ⟨k * p1, by rw [← Nat.div_mul_cancel hp1dvd, hk]; ring⟩
      have h12 : p1 * p2 ∣ m := by
        obtain ⟨k, hk⟩ := hp2dvd
        refine ⟨k, ?_⟩
        rw [← Nat.div_mul_cancel hp1dvd, hk]; ring
      have hp3dvdm : p3 ∣ m := by
        have hdv : p3 ∣ m / (p1 * p2) := by
          rwa [Nat.div_div_eq_div_mul] at hp3dvd
        exact hdv.trans (Nat.div_dvd_of_dvd h12)
      have hp3ne4 : (p3 : ℝ) ≠ (p4 : ℝ) := by
        intro heq
        have hp3eq : p3 = p4 := by exact_mod_cast heq
        have hsq : p3 ^ 2 ∣ m := by
          rw [← hprod, hp3eq]
          exact ⟨p1 * p2, by ring⟩
        have hlt := hGood p3 (Nat.mem_primeFactors.mpr ⟨hp3prime, hp3dvdm, hmne⟩) hsq
        linarith
      have hp3ltp4 : (p3 : ℝ) < (p4 : ℝ) := lt_of_le_of_ne hp3p4le hp3ne4
      have hp4ne1 : p4 ≠ p1 := by
        intro heq
        have hsq : p1 ^ 2 ∣ m := by
          rw [← hprod, heq]
          exact ⟨p2 * p3, by ring⟩
        have hlt := hGood p1 hp1mem hsq
        linarith
      have hp4ne2 : p4 ≠ p2 := by
        intro heq
        have hsq : p2 ^ 2 ∣ m := by
          rw [← hprod, heq]
          exact ⟨p1 * p3, by ring⟩
        have hlt := hGood p2 (Nat.mem_primeFactors.mpr ⟨hp2prime, hp2dvdm, hmne⟩) hsq
        linarith
      have memPr : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ Pr := by
        intro p hpp hpd
        simp only [Pr, N, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        refine ⟨?_, hpp⟩
        have h1 : (p : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast Nat.le_of_dvd hm0 hpd
        exact Nat.le_floor (by linarith)
      simp only [T, Finset.mem_sigma, Finset.mem_filter]
      refine ⟨memPr p1 hp1prime hp1dvd, memPr p2 hp2prime hp2dvdm, memPr p3 hp3prime hp3dvdm,
        memPr p4 hp4prime ⟨p1 * p2 * p3, by rw [← hprod]; ring⟩, hp4ne1, hp4ne2, ?_⟩
      unfold s219fAdm
      refine ⟨by rw [hcast]; exact hYm, by rw [hcast]; exact hmt, ?_, hp3p2, hp2p1, ?_, ?_,
        hp3ltp4⟩
      · rw [hcast]; exact hc1p3
      · rw [hcast]; exact hp1c4
      · rw [hcast]; exact hnotcov
    · rintro ⟨m1, p1, p2, p3⟩ h1 ⟨m2, q1, q2, q3⟩ h2 heq
      simp only [S, Finset.mem_sigma, Finset.mem_filter] at h1 h2
      obtain ⟨⟨_, _⟩, hp1A, hp2A, hp3A, _⟩ := h1
      obtain ⟨⟨_, _⟩, hq1A, hq2A, hq3A, _⟩ := h2
      simp only [A1, A2, A3, Finset.mem_filter] at hp1A hp2A hp3A hq1A hq2A hq3A
      have d1a : p1 ∣ m1 := (Nat.mem_primeFactors.mp hp1A.1).2.1
      have d1b : p2 ∣ m1 / p1 := (Nat.mem_primeFactors.mp hp2A.1).2.1
      have d1c : p3 ∣ m1 / p1 / p2 := (Nat.mem_primeFactors.mp hp3A.1).2.1
      have d2a : q1 ∣ m2 := (Nat.mem_primeFactors.mp hq1A.1).2.1
      have d2b : q2 ∣ m2 / q1 := (Nat.mem_primeFactors.mp hq2A.1).2.1
      have d2c : q3 ∣ m2 / q1 / q2 := (Nat.mem_primeFactors.mp hq3A.1).2.1
      have heq' : (⟨p1, ⟨p2, ⟨p3, m1 / p1 / p2 / p3⟩⟩⟩ : (_ : ℕ) × (_ : ℕ) × (_ : ℕ) × ℕ)
          = ⟨q1, ⟨q2, ⟨q3, m2 / q1 / q2 / q3⟩⟩⟩ := heq
      have hp1e : p1 = q1 := by simpa using congrArg Sigma.fst heq'
      have h2' : (⟨p2, ⟨p3, m1 / p1 / p2 / p3⟩⟩ : (_ : ℕ) × (_ : ℕ) × ℕ) =
          ⟨q2, ⟨q3, m2 / q1 / q2 / q3⟩⟩ := congrArg Sigma.snd heq'
      have hp2e : p2 = q2 := by simpa using congrArg Sigma.fst h2'
      have h3' : (⟨p3, m1 / p1 / p2 / p3⟩ : (_ : ℕ) × ℕ) = ⟨q3, m2 / q1 / q2 / q3⟩ :=
        congrArg Sigma.snd h2'
      have hp3e : p3 = q3 := by simpa using congrArg Sigma.fst h3'
      have hlast : m1 / p1 / p2 / p3 = m2 / q1 / q2 / q3 := by
        simpa using congrArg Sigma.snd h3'
      have e1 : p1 * p2 * p3 * (m1 / p1 / p2 / p3) = m1 := s219f_prod_recover d1a d1b d1c
      have e2 : q1 * q2 * q3 * (m2 / q1 / q2 / q3) = m2 := s219f_prod_recover d2a d2b d2c
      have hm : m1 = m2 := by
        rw [← e1, ← e2, hlast, hp1e, hp2e, hp3e]
      show (⟨m1, ⟨p1, ⟨p2, p3⟩⟩⟩ : (_ : ℕ) × (_ : ℕ) × (_ : ℕ) × ℕ) = ⟨m2, ⟨q1, ⟨q2, q3⟩⟩⟩
      rw [hm, hp1e, hp2e, hp3e]
    · rintro ⟨q1, q2, q3, q4⟩ hb
      simp only [T, Finset.mem_sigma, Finset.mem_filter] at hb
      obtain ⟨hq1, hq2, hq3, hq4, hne41, hne42, hadm⟩ := hb
      have hq1p : q1.Prime := (Finset.mem_filter.mp hq1).2
      have hq2p : q2.Prime := (Finset.mem_filter.mp hq2).2
      have hq3p : q3.Prime := (Finset.mem_filter.mp hq3).2
      have hq4p : q4.Prime := (Finset.mem_filter.mp hq4).2
      have hq1pos : 0 < q1 := hq1p.pos
      have hq2pos : 0 < q2 := hq2p.pos
      have hq3pos : 0 < q3 := hq3p.pos
      have hq4pos : 0 < q4 := hq4p.pos
      unfold s219fAdm at hadm
      obtain ⟨hYm, hmt, hc1q3, hq3q2, hq2q1, hq1c4, hnc, hq3q4⟩ := hadm
      set m : ℕ := q1 * q2 * q3 * q4 with hmdef
      have hmcast : (m : ℝ) = (q1 : ℝ) * (q2 : ℝ) * (q3 : ℝ) * (q4 : ℝ) := by
        rw [hmdef]; push_cast; ring
      have hm0 : m ≠ 0 := by rw [hmdef]; positivity
      have hdv1 : m / q1 = q2 * q3 * q4 := by
        rw [hmdef, show q1 * q2 * q3 * q4 = q1 * (q2 * q3 * q4) by ring,
          Nat.mul_div_right _ hq1pos]
      have hdv2 : m / q1 / q2 = q3 * q4 := by
        rw [hdv1, show q2 * q3 * q4 = q2 * (q3 * q4) by ring, Nat.mul_div_right _ hq2pos]
      have hdv3 : m / q1 / q2 / q3 = q4 := by
        rw [hdv2, Nat.mul_div_right _ hq3pos]
      have hq12 : q1 ≠ q2 := by intro h; rw [h] at hq2q1; linarith
      have hq13 : q1 ≠ q3 := by intro h; rw [h] at hq2q1; linarith
      have hq23 : q2 ≠ q3 := by intro h; rw [h] at hq3q2; linarith
      have hq34 : q3 ≠ q4 := by intro h; rw [h] at hq3q4; linarith
      have hq14 : q1 ≠ q4 := fun h => hne41 h.symm
      have hq24 : q2 ≠ q4 := fun h => hne42 h.symm
      have hs1 : Squarefree q1 := hq1p.prime.squarefree
      have hs2 : Squarefree q2 := hq2p.prime.squarefree
      have hs3 : Squarefree q3 := hq3p.prime.squarefree
      have hs4 : Squarefree q4 := hq4p.prime.squarefree
      have hsq12 : Squarefree (q1 * q2) := by
        rw [squarefree_mul_iff]
        exact ⟨Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes hq1p hq2p).mpr hq12), hs1, hs2⟩
      have hsq123 : Squarefree (q1 * q2 * q3) := by
        rw [squarefree_mul_iff]
        exact ⟨Nat.coprime_iff_isRelPrime.mp
          (Nat.Coprime.mul_left ((Nat.coprime_primes hq1p hq3p).mpr hq13)
            ((Nat.coprime_primes hq2p hq3p).mpr hq23)), hsq12, hs3⟩
      have hSq : Squarefree m := by
        rw [hmdef, squarefree_mul_iff]
        exact ⟨Nat.coprime_iff_isRelPrime.mp
          (Nat.Coprime.mul_left
            (Nat.Coprime.mul_left ((Nat.coprime_primes hq1p hq4p).mpr hq14)
              ((Nat.coprime_primes hq2p hq4p).mpr hq24))
            ((Nat.coprime_primes hq3p hq4p).mpr hq34)), hsq123, hs4⟩
      have hGood : ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ c1 := by
        intro p hp hp2
        have hnot := (Nat.squarefree_iff_prime_squarefree.mp hSq) p
          (Nat.mem_primeFactors.mp hp).1
        exact absurd (by rw [sq] at hp2; exact hp2) hnot
      have hindne : ind m ≠ 0 := by
        simp only [ind]
        rw [ite_eq_left hGood]
        norm_num
      have hq1mem : q1 ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq1p, ⟨q2 * q3 * q4, by rw [hmdef]; ring⟩, hm0⟩
      have hq2mem : q2 ∈ (m / q1).primeFactors := by
        rw [hdv1]
        exact Nat.mem_primeFactors.mpr ⟨hq2p, ⟨q3 * q4, by ring⟩, by positivity⟩
      have hq3mem : q3 ∈ (m / q1 / q2).primeFactors := by
        rw [hdv2]
        exact Nat.mem_primeFactors.mpr ⟨hq3p, ⟨q4, by ring⟩, by positivity⟩
      have hc1q1 : (m : ℝ) ^ c1 ≤ (q1 : ℝ) := by
        rw [hmcast]; linarith
      have hc1q2 : (m : ℝ) ^ c1 ≤ (q2 : ℝ) := by
        rw [hmcast]; linarith
      have hc1q3' : (m : ℝ) ^ c1 ≤ (q3 : ℝ) := by
        rw [hmcast]; exact hc1q3
      have hq1c4' : (q1 : ℝ) < (m : ℝ) ^ c4 := by
        rw [hmcast]; exact hq1c4
      have hgne : g m q1 q2 q3 ≠ 0 := by
        have hcond : ¬ upperPrimeCovered ε (Real.log (q1 : ℝ) / Real.log (m : ℝ))
            (Real.log (q2 : ℝ) / Real.log (m : ℝ)) (Real.log (q3 : ℝ) / Real.log (m : ℝ)) ∧
            (m / q1 / q2 / q3).Prime := by
          refine ⟨?_, ?_⟩
          · rw [hmcast]; exact hnc
          · rw [hdv3]; exact hq4p
        simp only [g]
        rw [ite_eq_left hcond]
        unfold upperRough
        rw [hdv3]
        rw [ite_eq_left]
        · norm_num
        · intro p hp
          rw [Nat.Prime.primeFactors hq4p] at hp
          rw [Finset.mem_singleton] at hp
          rw [hp]
          linarith
      have hmR : m ∈ R := by
        simp only [R, Finset.mem_filter, rightInterval, Finset.mem_Ioc]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [Nat.floor_lt (by positivity)]
          rw [hmcast]; exact hYm
        · apply Nat.le_floor
          rw [hmcast]
          linarith
        · rw [hmcast]; exact hmt
      refine ⟨⟨m, ⟨q1, ⟨q2, q3⟩⟩⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_sigma, Finset.mem_filter]
        refine ⟨⟨hmR, hindne⟩, ?_, ?_, ?_, hgne⟩
        · simp only [A1, Finset.mem_filter]
          exact ⟨hq1mem, hc1q1, hq1c4'⟩
        · simp only [A2, Finset.mem_filter]
          exact ⟨hq2mem, hc1q2, hq2q1⟩
        · simp only [A3, Finset.mem_filter]
          exact ⟨hq3mem, hc1q3', hq3q2⟩
      · show (⟨q1, ⟨q2, ⟨q3, m / q1 / q2 / q3⟩⟩⟩ : (_ : ℕ) × (_ : ℕ) × (_ : ℕ) × ℕ) =
          ⟨q1, ⟨q2, ⟨q3, q4⟩⟩⟩
        rw [hdv3]
  have hS : (∑ m ∈ R, (∑ p1 ∈ A1 m, ∑ p2 ∈ A2 m p1, ∑ p3 ∈ A3 m p1 p2, g m p1 p2 p3) * ind m)
      = ((S.card : ℕ) : ℝ) := s219f_sum_to_card R A1 A2 A3 g ind hg hi
  have hTcard : T.card = ∑ p1 ∈ Pr, ∑ p2 ∈ Pr, ∑ p3 ∈ Pr,
      (Pr.filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
        s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card := by
    simp only [T]
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun p1 _ => by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl (fun p2 _ => Finset.card_sigma _ _))
  calc (∑ m ∈ R, (∑ p1 ∈ A1 m, ∑ p2 ∈ A2 m p1, ∑ p3 ∈ A3 m p1 p2, g m p1 p2 p3) * ind m)
      = ((S.card : ℕ) : ℝ) := hS
    _ = ((T.card : ℕ) : ℝ) := by rw [hbij]
    _ = (∑ p1 ∈ Pr, ∑ p2 ∈ Pr, ∑ p3 ∈ Pr,
          (((Pr.filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
            s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ)) := by
        rw [hTcard]; push_cast; rfl



/-! ### Generic helpers for the innermost prime count

The admissible set of the innermost variable `v` is cut out by finitely many half lines in `v`,
each coming from a linear inequality in `s = 1 / log (p1 p2 p3 v)`. The lemmas below set up the
translation of a single atom, and the cell decomposition of the real line by a finite set of
endpoints. -/

/-- The naturals in `(a, b]`, as a `Finset`, are `Finset.Ioc ⌊a⌋₊ ⌊b⌋₊`. -/
private lemma s219f_nat_Ioc_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} :
    n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ↔ a < n ∧ (n : ℝ) ≤ b := by
  rw [Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.floor_lt ha).mp h1, le_trans (by exact_mod_cast h2) (Nat.floor_le hb)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.floor_lt ha).mpr h1, Nat.le_floor h2⟩

/-- The atom `s ≤ r` with `r > 0`, where `s = 1 / log (M v)`, is the half line `exp(1/r)/M ≤ v`. -/
private lemma s219f_s_le_pos {M r v : ℝ} (hM : 0 < M) (hv : 1 < M * v) (hr : 0 < r) :
    1 / Real.log (M * v) ≤ r ↔ Real.exp (1 / r) / M ≤ v := by
  have hMv : 0 < M * v := by linarith
  have hL : 0 < Real.log (M * v) := Real.log_pos hv
  have h1 : 1 / Real.log (M * v) ≤ r ↔ 1 ≤ r * Real.log (M * v) := by
    rw [div_le_iff₀ hL]
  have h2 : (1 : ℝ) ≤ r * Real.log (M * v) ↔ 1 / r ≤ Real.log (M * v) := by
    rw [div_le_iff₀ hr]; constructor <;> intro h <;> linarith
  have h3 : 1 / r ≤ Real.log (M * v) ↔ Real.exp (1 / r) ≤ M * v := by
    constructor
    · intro h; calc Real.exp (1 / r) ≤ Real.exp (Real.log (M * v)) := Real.exp_le_exp.mpr h
        _ = M * v := Real.exp_log hMv
    · intro h; rw [← Real.log_exp (1 / r)]
      exact Real.log_le_log (Real.exp_pos _) h
  have h4 : Real.exp (1 / r) ≤ M * v ↔ Real.exp (1 / r) / M ≤ v := by
    rw [div_le_iff₀ hM]; constructor <;> intro h <;> linarith
  rw [h1, h2, h3, h4]

/-- The atom `r ≤ s` with `r > 0`, where `s = 1 / log (M v)`, is the half line `v ≤ exp(1/r)/M`. -/
private lemma s219f_le_s_pos {M r v : ℝ} (hM : 0 < M) (hv : 1 < M * v) (hr : 0 < r) :
    r ≤ 1 / Real.log (M * v) ↔ v ≤ Real.exp (1 / r) / M := by
  have hMv : 0 < M * v := by linarith
  have hL : 0 < Real.log (M * v) := Real.log_pos hv
  have h1 : r ≤ 1 / Real.log (M * v) ↔ r * Real.log (M * v) ≤ 1 := by
    rw [le_div_iff₀ hL]
  have h2 : r * Real.log (M * v) ≤ 1 ↔ Real.log (M * v) ≤ 1 / r := by
    rw [le_div_iff₀ hr]; constructor <;> intro h <;> linarith
  have h3 : Real.log (M * v) ≤ 1 / r ↔ M * v ≤ Real.exp (1 / r) := by
    constructor
    · intro h
      calc M * v = Real.exp (Real.log (M * v)) := (Real.exp_log hMv).symm
        _ ≤ Real.exp (1 / r) := Real.exp_le_exp.mpr h
    · intro h; rw [← Real.log_exp (1 / r)]
      exact Real.log_le_log hMv h
  have h4 : M * v ≤ Real.exp (1 / r) ↔ v ≤ Real.exp (1 / r) / M := by
    rw [le_div_iff₀ hM]; constructor <;> intro h <;> linarith
  rw [h1, h2, h3, h4]

/-- The atom `s ≤ r` with `r ≤ 0` is false. -/
private lemma s219f_s_le_nonpos {M r v : ℝ} (hv : 1 < M * v) (hr : r ≤ 0) :
    ¬ (1 / Real.log (M * v) ≤ r) := by
  have hL : 0 < Real.log (M * v) := Real.log_pos hv
  have hpos : 0 < 1 / Real.log (M * v) := by positivity
  linarith

/-- The atom `r ≤ s` with `r ≤ 0` is true. -/
private lemma s219f_le_s_nonpos {M r v : ℝ} (hv : 1 < M * v) (hr : r ≤ 0) :
    r ≤ 1 / Real.log (M * v) := by
  have hL : 0 < Real.log (M * v) := Real.log_pos hv
  have hpos : 0 < 1 / Real.log (M * v) := by positivity
  linarith

/-- One atom of the deleted-set conditions, in the form `α s ≤ β` with `s = 1 / log (M v)`, is
transported across two values of `v` that sit in the same cell of the endpoint set `R`. -/
private lemma s219f_atom_le {R : Finset ℝ} {M α β v w : ℝ} (hM : 0 < M)
    (hv : 1 < M * v) (hw : 1 < M * w)
    (hR : Real.exp (1 / (β / α)) / M ∈ R)
    (hcell : ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) :
    α * (1 / Real.log (M * v)) ≤ β ↔ α * (1 / Real.log (M * w)) ≤ β := by
  by_cases hα : α = 0
  · rw [hα]; norm_num
  · set r : ℝ := β / α with hrdef
    have hR' : Real.exp (1 / r) / M ∈ R := by rw [hrdef]; exact hR
    have hρ := hcell _ hR'
    have hsv : 0 < 1 / Real.log (M * v) := by
      have : 0 < Real.log (M * v) := Real.log_pos hv
      positivity
    have hsw : 0 < 1 / Real.log (M * w) := by
      have : 0 < Real.log (M * w) := Real.log_pos hw
      positivity
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hkey : ∀ z : ℝ, α * (1 / Real.log (M * z)) ≤ β ↔ r ≤ 1 / Real.log (M * z) := by
        intro z
        have hz : r = β / α := hrdef
        rw [hz, div_le_iff_of_neg hneg]
        constructor <;> intro h <;> linarith
      rw [hkey v, hkey w]
      by_cases hr : 0 < r
      · rw [s219f_le_s_pos hM hv hr, s219f_le_s_pos hM hw hr]
        exact hρ.2
      · push_neg at hr
        exact ⟨fun _ => s219f_le_s_nonpos hw hr, fun _ => s219f_le_s_nonpos hv hr⟩
    · have hkey : ∀ z : ℝ, α * (1 / Real.log (M * z)) ≤ β ↔ 1 / Real.log (M * z) ≤ r := by
        intro z
        have hz : r = β / α := hrdef
        rw [hz, le_div_iff₀ hpos]
        constructor <;> intro h <;> linarith
      rw [hkey v, hkey w]
      by_cases hr : 0 < r
      · rw [s219f_s_le_pos hM hv hr, s219f_s_le_pos hM hw hr]
        exact hρ.1
      · push_neg at hr
        exact ⟨fun h => absurd h (s219f_s_le_nonpos hv hr),
          fun h => absurd h (s219f_s_le_nonpos hw hr)⟩

/-- One atom of the deleted-set conditions, in the form `β ≤ α s` with `s = 1 / log (M v)`. -/
private lemma s219f_atom_ge {R : Finset ℝ} {M α β v w : ℝ} (hM : 0 < M)
    (hv : 1 < M * v) (hw : 1 < M * w)
    (hR : Real.exp (1 / (β / α)) / M ∈ R)
    (hcell : ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) :
    β ≤ α * (1 / Real.log (M * v)) ↔ β ≤ α * (1 / Real.log (M * w)) := by
  by_cases hα : α = 0
  · rw [hα]; norm_num
  · set r : ℝ := β / α with hrdef
    have hR' : Real.exp (1 / r) / M ∈ R := by rw [hrdef]; exact hR
    have hρ := hcell _ hR'
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hkey : ∀ z : ℝ, β ≤ α * (1 / Real.log (M * z)) ↔ 1 / Real.log (M * z) ≤ r := by
        intro z
        have hz : r = β / α := hrdef
        rw [hz, le_div_iff_of_neg hneg]
        constructor <;> intro h <;> linarith
      rw [hkey v, hkey w]
      by_cases hr : 0 < r
      · rw [s219f_s_le_pos hM hv hr, s219f_s_le_pos hM hw hr]
        exact hρ.1
      · push_neg at hr
        exact ⟨fun h => absurd h (s219f_s_le_nonpos hv hr),
          fun h => absurd h (s219f_s_le_nonpos hw hr)⟩
    · have hkey : ∀ z : ℝ, β ≤ α * (1 / Real.log (M * z)) ↔ r ≤ 1 / Real.log (M * z) := by
        intro z
        have hz : r = β / α := hrdef
        rw [hz, div_le_iff₀ hpos]
        constructor <;> intro h <;> linarith
      rw [hkey v, hkey w]
      by_cases hr : 0 < r
      · rw [s219f_le_s_pos hM hv hr, s219f_le_s_pos hM hw hr]
        exact hρ.2
      · push_neg at hr
        exact ⟨fun _ => s219f_le_s_nonpos hw hr, fun _ => s219f_le_s_nonpos hv hr⟩

/-- The cells of a finite set of real endpoints: the set of endpoints strictly below a point
determines the interval in which the point lies, and conversely. -/
private lemma s219f_cell_iff {R σ : Finset ℝ} (hσR : σ ⊆ R) (hne : σ.Nonempty)
    (hne' : (R \ σ).Nonempty) {v : ℝ} :
    R.filter (fun r => r < v) = σ ↔ v ∈ Set.Ioc (σ.max' hne) ((R \ σ).min' hne') := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hm : σ.max' hne ∈ R.filter (fun r => r < v) := by
        rw [h]; exact σ.max'_mem hne
      exact (Finset.mem_filter.mp hm).2
    · by_contra hc
      have hlt : (R \ σ).min' hne' < v := not_le.mp hc
      have hb : (R \ σ).min' hne' ∈ R \ σ := (R \ σ).min'_mem hne'
      have hmem : (R \ σ).min' hne' ∈ R.filter (fun r => r < v) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hlt⟩
      rw [h] at hmem
      exact (Finset.mem_sdiff.mp hb).2 hmem
  · rintro ⟨h1, h2⟩
    ext r
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hrR, hrv⟩
      by_contra hcon
      have hmem : r ∈ R \ σ := Finset.mem_sdiff.mpr ⟨hrR, hcon⟩
      have := (R \ σ).min'_le r hmem
      linarith
    · intro hrσ
      exact ⟨hσR hrσ, lt_of_le_of_lt (σ.le_max' r hrσ) h1⟩

/-- Saturation of one of the twelve pair regions of P0069 Lemma 33: with `s = 1/log(M v)`, every
atom of `upperPairRegion ε (κ1 s) (κ2 s)` is a linear inequality in `s`, hence a half line in `v`;
two points of the same cell of the endpoint set `R` therefore satisfy the same atoms. -/
private lemma s219f_region_sat {R Rs KS : Finset ℝ} {M ε κ1 κ2 v w : ℝ} (hM : 0 < M)
    (hv : 1 < M * v) (hw : 1 < M * w)
    (hcell : ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ))
    (hfac : ∀ r ∈ Rs, Real.exp (1 / r) / M ∈ R)
    (h0 : (0 : ℝ) ∈ Rs)
    (hdiv : ∀ c ∈ ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
      (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ), ∀ κ ∈ KS, c / κ ∈ Rs)
    (h20 : ∀ a ∈ KS, ∀ b ∈ KS, (2 * (1 / 16 - 1 / 10 ^ 5) - ε) / (2 * b - a) ∈ Rs)
    (h43 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + 3 * b) ∈ Rs)
    (h41 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + b) ∈ Rs)
    (hκ1 : κ1 ∈ KS) (hκ2 : κ2 ∈ KS) :
    upperPairRegion ε (κ1 * (1 / Real.log (M * v))) (κ2 * (1 / Real.log (M * v))) ↔
      upperPairRegion ε (κ1 * (1 / Real.log (M * w))) (κ2 * (1 / Real.log (M * w))) := by
  have hc1 : (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ∈
      ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
        (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ) := by simp
  have hc3 : (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε ∈
      ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
        (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ) := by simp
  have hhc : (1 / 2 : ℝ) ∈
      ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
        (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ) := by simp
  have hp1 : (2 * (1 / 16 - 1 / 10 ^ 5) - ε) ∈
      ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ) := by simp
  have hp2 : (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ∈
      ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ) := by simp
  set sv : ℝ := 1 / Real.log (M * v) with hsv
  set sw : ℝ := 1 / Real.log (M * w) with hsw
  -- the ten atoms, as half lines in `v` and `w`
  have e1 : (κ2 * sv ≤ κ1 * sv) ↔ (κ2 * sw ≤ κ1 * sw) := by
    have h := s219f_atom_le (R := R) (M := M) (α := κ2 - κ1) (β := 0) (v := v) (w := w)
      hM hv hw (by simpa using hfac 0 h0) hcell
    simpa only [sub_mul, sub_nonpos] using h
  have e2 : (κ1 * sv ≤ 1 / 2) ↔ (κ1 * sw ≤ 1 / 2) :=
    s219f_atom_le (R := R) (M := M) (α := κ1) (β := 1 / 2) (v := v) (w := w) hM hv hw
      (hfac _ (hdiv _ hhc _ hκ1)) hcell
  have e3 : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ κ2 * sv) ↔
      ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ κ2 * sw) :=
    s219f_atom_ge (R := R) (M := M) (α := κ2) (β := (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε)
      (v := v) (w := w) hM hv hw (hfac _ (hdiv _ hc1 _ hκ2)) hcell
  have e4 : (κ2 * sv ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ↔
      (κ2 * sw ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) :=
    s219f_atom_le (R := R) (M := M) (α := κ2) (β := (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε)
      (v := v) (w := w) hM hv hw (hfac _ (hdiv _ hc3 _ hκ2)) hcell
  have e5a : (2 * (κ2 * sv) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sv) ↔
      (2 * (κ2 * sw) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sw) := by
    have h := s219f_atom_le (R := R) (M := M) (α := 2 * κ2 - κ1)
      (β := 2 * (1 / 16 - 1 / 10 ^ 5) - ε) (v := v) (w := w) hM hv hw
      (hfac _ (h20 κ1 hκ1 κ2 hκ2)) hcell
    have r1 : (2 * (κ2 * sv) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sv) ↔
        ((2 * κ2 - κ1) * sv ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
      constructor <;> intro hh <;> linarith
    have r2 : (2 * (κ2 * sw) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sw) ↔
        ((2 * κ2 - κ1) * sw ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
      constructor <;> intro hh <;> linarith
    rw [r1, r2]; exact h
  have e5b : (κ1 * sv ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ↔
      (κ1 * sw ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) :=
    s219f_atom_le (R := R) (M := M) (α := κ1) (β := (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε)
      (v := v) (w := w) hM hv hw (hfac _ (hdiv _ hc3 _ hκ1)) hcell
  have conv6 : ∀ z : ℝ, (|4 * (κ1 * z) + 3 * (κ2 * z) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      ((2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + 3 * κ2) * z) ∧
        ((4 * κ1 + 3 * κ2) * z ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) := by
    intro z
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have conv7 : ∀ z : ℝ, (|4 * (κ1 * z) + (κ2 * z) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      ((2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + κ2) * z) ∧
        ((4 * κ1 + κ2) * z ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε))) := by
    intro z
    rw [abs_le]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hup6 : ((4 * κ1 + 3 * κ2) * sv ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ↔
      ((4 * κ1 + 3 * κ2) * sw ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) :=
    s219f_atom_le (R := R) (M := M) (α := 4 * κ1 + 3 * κ2)
      (β := 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) (v := v) (w := w) hM hv hw
      (hfac _ (h43 _ hp1 _ hκ1 _ hκ2)) hcell
  have hlo6 : (2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + 3 * κ2) * sv) ↔
      (2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + 3 * κ2) * sw) :=
    s219f_atom_ge (R := R) (M := M) (α := 4 * κ1 + 3 * κ2)
      (β := 2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε))) (v := v) (w := w) hM hv hw
      (hfac _ (h43 _ hp2 _ hκ1 _ hκ2)) hcell
  have e6 : (|4 * (κ1 * sv) + 3 * (κ2 * sv) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      (|4 * (κ1 * sw) + 3 * (κ2 * sw) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
    simp only [conv6]
    exact and_congr hlo6 hup6
  have hup7 : ((4 * κ1 + κ2) * sv ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ↔
      ((4 * κ1 + κ2) * sw ≤ 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) :=
    s219f_atom_le (R := R) (M := M) (α := 4 * κ1 + κ2)
      (β := 2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) (v := v) (w := w) hM hv hw
      (hfac _ (h41 _ hp1 _ hκ1 _ hκ2)) hcell
  have hlo7 : (2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + κ2) * sv) ↔
      (2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε)) ≤ (4 * κ1 + κ2) * sw) :=
    s219f_atom_ge (R := R) (M := M) (α := 4 * κ1 + κ2)
      (β := 2 + (-(2 * (1 / 16 - 1 / 10 ^ 5) - ε))) (v := v) (w := w) hM hv hw
      (hfac _ (h41 _ hp2 _ hκ1 _ hκ2)) hcell
  have e7 : (|4 * (κ1 * sv) + (κ2 * sv) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      (|4 * (κ1 * sw) + (κ2 * sw) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
    simp only [conv7]
    exact and_congr hlo7 hup7
  have e5 : ((2 * (κ2 * sv) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sv ∧
        κ1 * sv ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ∨
        |4 * (κ1 * sv) + 3 * (κ2 * sv) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
        |4 * (κ1 * sv) + (κ2 * sv) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) ↔
      ((2 * (κ2 * sw) - (2 * (1 / 16 - 1 / 10 ^ 5)) + ε ≤ κ1 * sw ∧
        κ1 * sw ≤ (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) ∨
        |4 * (κ1 * sw) + 3 * (κ2 * sw) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε ∨
        |4 * (κ1 * sw) + (κ2 * sw) - 2| ≤ 2 * (1 / 16 - 1 / 10 ^ 5) - ε) := by
    exact or_congr (and_congr e5a e5b) (or_congr e6 e7)
  unfold upperPairRegion
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨e1.mp h1, e2.mp h2, e3.mp h3, e4.mp h4, e5.mp h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨e1.mpr h1, e2.mpr h2, e3.mpr h3, e4.mpr h4, e5.mpr h5⟩⟩

/-- Saturation of the twelve Lemma 33 groupings: `upperPrimeCovered` is a disjunction of twelve
pair regions, each carried across the cell by `s219f_region_sat`. -/
private lemma s219f_covered_sat {R Rs KS : Finset ℝ} {M ε l1 l2 l3 v w : ℝ} (hM : 0 < M)
    (hv : 1 < M * v) (hw : 1 < M * w)
    (hcell : ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ))
    (hfac : ∀ r ∈ Rs, Real.exp (1 / r) / M ∈ R)
    (h0 : (0 : ℝ) ∈ Rs)
    (hdiv : ∀ c ∈ ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
      (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ), ∀ κ ∈ KS, c / κ ∈ Rs)
    (h20 : ∀ a ∈ KS, ∀ b ∈ KS, (2 * (1 / 16 - 1 / 10 ^ 5) - ε) / (2 * b - a) ∈ Rs)
    (h43 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + 3 * b) ∈ Rs)
    (h41 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + b) ∈ Rs)
    (h1 : l1 ∈ KS) (h2 : l2 ∈ KS) (h3 : l3 ∈ KS)
    (h12 : l1 + l2 ∈ KS) (h13 : l1 + l3 ∈ KS) (h23 : l2 + l3 ∈ KS) :
    upperPrimeCovered ε (l1 * (1 / Real.log (M * v))) (l2 * (1 / Real.log (M * v)))
        (l3 * (1 / Real.log (M * v))) ↔
      upperPrimeCovered ε (l1 * (1 / Real.log (M * w))) (l2 * (1 / Real.log (M * w)))
        (l3 * (1 / Real.log (M * w))) := by
  have RS : ∀ (k1 k2 : ℝ), k1 ∈ KS → k2 ∈ KS →
      (upperPairRegion ε (k1 * (1 / Real.log (M * v))) (k2 * (1 / Real.log (M * v))) ↔
        upperPairRegion ε (k1 * (1 / Real.log (M * w))) (k2 * (1 / Real.log (M * w)))) := by
    intro k1 k2 hk1 hk2
    exact s219f_region_sat (R := R) (Rs := Rs) (KS := KS) (M := M) (ε := ε) (κ1 := k1) (κ2 := k2)
      (v := v) (w := w) hM hv hw hcell hfac h0 hdiv h20 h43 h41 hk1 hk2
  unfold upperPrimeCovered
  simp only [← add_mul]
  rw [RS l1 l2 h1 h2, RS l2 l1 h2 h1, RS l1 l3 h1 h3, RS l3 l1 h3 h1, RS l2 l3 h2 h3,
    RS l3 l2 h3 h2, RS (l1 + l2) l3 h12 h3, RS l3 (l1 + l2) h3 h12, RS (l1 + l3) l2 h13 h2,
    RS l2 (l1 + l3) h2 h13, RS (l2 + l3) l1 h23 h1, RS l1 (l2 + l3) h1 h23]

/-- Saturation of the admissible set `(fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v)` in the innermost variable: the five explicit
conditions are half lines in `v`, and the deleted-set condition is `s219f_covered_sat`. -/
private lemma s219f_adm_sat {R Rs KS : Finset ℝ} {ε x t p1 p2 p3 v w : ℝ}
    (hM : 0 < p1 * p2 * p3) (hc1 : 0 < upperC1 ε) (hc4 : 0 < upperC4 ε)
    (hp1pos : 0 < p1) (hp3pos : 0 < p3)
    (hv : 1 < (p1 * p2 * p3) * v) (hw : 1 < (p1 * p2 * p3) * w)
    (hcell : ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ))
    (hfac : ∀ r ∈ Rs, Real.exp (1 / r) / (p1 * p2 * p3) ∈ R)
    (h0 : (0 : ℝ) ∈ Rs)
    (hdiv : ∀ c ∈ ({1 / 2, (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
      (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ), ∀ κ ∈ KS, c / κ ∈ Rs)
    (h20 : ∀ a ∈ KS, ∀ b ∈ KS, (2 * (1 / 16 - 1 / 10 ^ 5) - ε) / (2 * b - a) ∈ Rs)
    (h43 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + 3 * b) ∈ Rs)
    (h41 : ∀ c ∈ ({2 * (1 / 16 - 1 / 10 ^ 5) - ε, -(2 * (1 / 16 - 1 / 10 ^ 5) - ε)} : Finset ℝ),
      ∀ a ∈ KS, ∀ b ∈ KS, (2 + c) / (4 * a + b) ∈ Rs)
    (hl1 : Real.log p1 ∈ KS) (hl2 : Real.log p2 ∈ KS) (hl3 : Real.log p3 ∈ KS)
    (hl12 : Real.log p1 + Real.log p2 ∈ KS) (hl13 : Real.log p1 + Real.log p3 ∈ KS)
    (hl23 : Real.log p2 + Real.log p3 ∈ KS)
    (hY : x ^ (11 / 20 + ε) / (p1 * p2 * p3) ∈ R)
    (ht : t / (p1 * p2 * p3) ∈ R)
    (hp3 : p3 ^ (1 / upperC1 ε) / (p1 * p2 * p3) ∈ R)
    (hp1 : p1 ^ (1 / upperC4 ε) / (p1 * p2 * p3) ∈ R)
    (hp3' : p3 ∈ R) :
    (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t p1 p2 p3 v ↔ (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t p1 p2 p3 w := by
  have hM0 : 0 < p1 * p2 * p3 := hM
  have hstrict : ∀ ρ ∈ R, (ρ < v ↔ ρ < w) := fun ρ hρ =>
    (not_le.symm).trans ((not_congr (hcell ρ hρ).2).trans not_le)
  have key1 : ∀ z : ℝ, (x ^ (11 / 20 + ε) < (p1 * p2 * p3) * z ↔
      x ^ (11 / 20 + ε) / (p1 * p2 * p3) < z) := by
    intro z; rw [div_lt_iff₀ hM0]; constructor <;> intro h <;> linarith
  have key2 : ∀ z : ℝ, ((p1 * p2 * p3) * z ≤ t ↔ z ≤ t / (p1 * p2 * p3)) := by
    intro z; rw [le_div_iff₀ hM0]; constructor <;> intro h <;> linarith
  have key3 : ∀ z : ℝ, 1 < (p1 * p2 * p3) * z →
      (((p1 * p2 * p3) * z) ^ upperC1 ε ≤ p3 ↔ z ≤ p3 ^ (1 / upperC1 ε) / (p1 * p2 * p3)) := by
    intro z hz
    have hMz : 0 < (p1 * p2 * p3) * z := by linarith
    have hrw : (p3 ^ (1 / upperC1 ε)) ^ upperC1 ε = p3 := by
      rw [← Real.rpow_mul (le_of_lt hp3pos), one_div_mul_cancel hc1.ne', Real.rpow_one]
    have step1 : (((p1 * p2 * p3) * z) ^ upperC1 ε ≤ p3) ↔
        ((p1 * p2 * p3) * z ≤ p3 ^ (1 / upperC1 ε)) := by
      constructor
      · intro h
        by_contra hc
        push_neg at hc
        have h2 : (p3 ^ (1 / upperC1 ε)) ^ upperC1 ε < ((p1 * p2 * p3) * z) ^ upperC1 ε :=
          Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hp3pos _)) hc hc1
        rw [hrw] at h2
        linarith
      · intro h
        calc ((p1 * p2 * p3) * z) ^ upperC1 ε
            ≤ (p3 ^ (1 / upperC1 ε)) ^ upperC1 ε := Real.rpow_le_rpow (le_of_lt hMz) h hc1.le
          _ = p3 := hrw
    rw [step1, le_div_iff₀ hM0]
    constructor <;> intro h <;> linarith
  have key5 : ∀ z : ℝ, 1 < (p1 * p2 * p3) * z →
      (p1 < ((p1 * p2 * p3) * z) ^ upperC4 ε ↔
        p1 ^ (1 / upperC4 ε) / (p1 * p2 * p3) < z) := by
    intro z hz
    have hMz : 0 < (p1 * p2 * p3) * z := by linarith
    have hrw : (p1 ^ (1 / upperC4 ε)) ^ upperC4 ε = p1 := by
      rw [← Real.rpow_mul (le_of_lt hp1pos), one_div_mul_cancel hc4.ne', Real.rpow_one]
    have step1 : (p1 < ((p1 * p2 * p3) * z) ^ upperC4 ε) ↔
        (p1 ^ (1 / upperC4 ε) < (p1 * p2 * p3) * z) := by
      constructor
      · intro h
        by_contra hc
        push_neg at hc
        have h2 : ((p1 * p2 * p3) * z) ^ upperC4 ε ≤ p1 := by
          calc ((p1 * p2 * p3) * z) ^ upperC4 ε
              ≤ (p1 ^ (1 / upperC4 ε)) ^ upperC4 ε :=
                Real.rpow_le_rpow (le_of_lt hMz) hc hc4.le
            _ = p1 := hrw
        linarith
      · intro h
        calc p1 = (p1 ^ (1 / upperC4 ε)) ^ upperC4 ε := hrw.symm
          _ < ((p1 * p2 * p3) * z) ^ upperC4 ε :=
              Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hp1pos _)) h hc4
    rw [step1, div_lt_iff₀ hM0]
    constructor <;> intro h <;> linarith
  have e1 : (x ^ (11 / 20 + ε) < (p1 * p2 * p3) * v ↔
      x ^ (11 / 20 + ε) < (p1 * p2 * p3) * w) := by
    rw [key1 v, key1 w]; exact hstrict _ hY
  have e2 : ((p1 * p2 * p3) * v ≤ t ↔ (p1 * p2 * p3) * w ≤ t) := by
    rw [key2 v, key2 w]; exact (hcell _ ht).2
  have e3 : (((p1 * p2 * p3) * v) ^ upperC1 ε ≤ p3 ↔
      ((p1 * p2 * p3) * w) ^ upperC1 ε ≤ p3) := by
    rw [key3 v hv, key3 w hw]; exact (hcell _ hp3).2
  have e6 : (p1 < ((p1 * p2 * p3) * v) ^ upperC4 ε ↔
      p1 < ((p1 * p2 * p3) * w) ^ upperC4 ε) := by
    rw [key5 v hv, key5 w hw]; exact hstrict _ hp1
  have e7 : (¬ upperPrimeCovered ε
        (Real.log p1 * (1 / Real.log ((p1 * p2 * p3) * v)))
        (Real.log p2 * (1 / Real.log ((p1 * p2 * p3) * v)))
        (Real.log p3 * (1 / Real.log ((p1 * p2 * p3) * v))) ↔
      ¬ upperPrimeCovered ε
        (Real.log p1 * (1 / Real.log ((p1 * p2 * p3) * w)))
        (Real.log p2 * (1 / Real.log ((p1 * p2 * p3) * w)))
        (Real.log p3 * (1 / Real.log ((p1 * p2 * p3) * w)))) :=
    not_congr (s219f_covered_sat (R := R) (Rs := Rs) (KS := KS) (M := p1 * p2 * p3)
      (ε := ε) (l1 := Real.log p1) (l2 := Real.log p2) (l3 := Real.log p3)
      (v := v) (w := w) hM hv hw hcell hfac h0 hdiv h20 h43 h41 hl1 hl2 hl3 hl12 hl13 hl23)
  have e8 : (p3 < v ↔ p3 < w) := hstrict _ hp3'
  try dsimp only
  rw [div_eq_mul_one_div (Real.log p1) (Real.log (p1 * p2 * p3 * v)),
    div_eq_mul_one_div (Real.log p2) (Real.log (p1 * p2 * p3 * v)),
    div_eq_mul_one_div (Real.log p3) (Real.log (p1 * p2 * p3 * v)),
    div_eq_mul_one_div (Real.log p1) (Real.log (p1 * p2 * p3 * w)),
    div_eq_mul_one_div (Real.log p2) (Real.log (p1 * p2 * p3 * w)),
    div_eq_mul_one_div (Real.log p3) (Real.log (p1 * p2 * p3 * w))]
  exact ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ =>
      ⟨e1.mp a1, e2.mp a2, e3.mp a3, a4, a5, e6.mp a6, e7.mp a7, e8.mp a8⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ =>
      ⟨e1.mpr a1, e2.mpr a2, e3.mpr a3, a4, a5, e6.mpr a6, e7.mpr a7, e8.mpr a8⟩⟩
/-- The exponent `c1 = (1 + 7 θ2)/15 - ε` of P0069 page 50 is positive for `0 ≤ ε ≤ 10^(-8)`. -/
private lemma s219f_c1_pos {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC1 ε := by
  unfold upperC1; nlinarith [hε8]

/-- The exponent `c1` is at most `1/8`. -/
private lemma s219f_c1_le {ε : ℝ} (hε : 0 ≤ ε) : upperC1 ε ≤ 1 / 8 := by
  unfold upperC1; nlinarith [hε]

/-- The exponent `c4 = 1/4 + θ2/8 - ε` of P0069 page 50 is positive. -/
private lemma s219f_c4_pos {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC4 ε := by
  unfold upperC4; nlinarith [hε8]

/-- The exponent `c4` is at most `133/500`, so `1 - 3 c4 ≥ 1/5`. -/
private lemma s219f_c4_le {ε : ℝ} (hε : 0 ≤ ε) : upperC4 ε ≤ 133 / 500 := by
  unfold upperC4; nlinarith [hε]

/-- The three consequences of admissibility for the innermost variable `v`: it exceeds `2`, it is
at most `t / (p1 p2 p3)`, and `log v` is at least `(11/100) log x`. The last is the paper's
`v = m^(1 - a - b - c)` with `a, b, c < c4`, so the exponent of `v` in `m = p1 p2 p3 v` is at
least `1 - 3 c4 ≥ 1/5`, and `m > Y = x^(11/20 + ε)`. -/
private lemma s219f_adm_bounds {ε x t p1 p2 p3 v : ℝ}
    (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hx1 : 1 ≤ x) (hYt : x ^ (11 / 20 + ε) ≤ t)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) (hp3two : 2 ≤ p3)
    (hadm : (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t p1 p2 p3 v) :
    2 < v ∧ v ≤ t / (p1 * p2 * p3) ∧ (11 / 100) * Real.log x ≤ Real.log v := by
  try dsimp only at hadm
  obtain ⟨hYm, hmt, hc1p3, hp3p2, hp2p1, hp1c4, hnc, hp3v⟩ := hadm
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
  have hm1 : 1 < p1 * p2 * p3 * v := lt_of_le_of_lt hY1 hYm
  have hm0 : 0 < p1 * p2 * p3 * v := by linarith
  have hM0 : 0 < p1 * p2 * p3 := by positivity
  have hlogm : 0 < Real.log (p1 * p2 * p3 * v) := Real.log_pos hm1
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ hM0]; linarith
  · have hsplit : Real.log (p1 * p2 * p3 * v) =
        Real.log p1 + Real.log p2 + Real.log p3 + Real.log v := by
      rw [Real.log_mul (by positivity) (ne_of_gt (by linarith : (0:ℝ) < v))]
      rw [Real.log_mul (by positivity) (ne_of_gt hp3)]
      rw [Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2)]
    have hp1lt : Real.log p1 < upperC4 ε * Real.log (p1 * p2 * p3 * v) := by
      have h := Real.log_lt_log hp1 hp1c4
      rwa [Real.log_rpow hm0] at h
    have hp2lt : Real.log p2 < Real.log p1 := Real.log_lt_log hp2 hp2p1
    have hp3lt : Real.log p3 < Real.log p2 := Real.log_lt_log hp3 hp3p2
    have hc4 := s219f_c4_le hε
    have hlow : Real.log v > (1 - 3 * upperC4 ε) * Real.log (p1 * p2 * p3 * v) := by
      nlinarith [hsplit, hp1lt, hp2lt, hp3lt]
    have hlogY : Real.log (p1 * p2 * p3 * v) ≥ (11 / 20 + ε) * Real.log x := by
      have h := Real.log_le_log (by positivity : (0:ℝ) < x ^ (11 / 20 + ε)) (le_of_lt hYm)
      rwa [Real.log_rpow (by linarith : (0:ℝ) < x)] at h
    nlinarith [hlow, hc4, hlogY, hlogx, hlogm]



set_option maxHeartbeats 4000000
/-- A product of two cardinal bounds, in `ℝ`. -/
private lemma s219f_card_bound {m k : ℕ} (h1 : m + 1 ≤ 206) (h2 : k + 1 ≤ 2 ^ (205 : ℕ) + 1) :
    ((m + 1) * (k + 1) : ℝ) ≤ 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) := by
  have hnat : (m + 1) * (k + 1) ≤ 206 * (2 ^ (205 : ℕ) + 1) := Nat.mul_le_mul h1 h2
  calc ((m + 1) * (k + 1) : ℝ) = (((m + 1) * (k + 1) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((206 * (2 ^ (205 : ℕ) + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) := by push_cast; ring

private lemma s219f_card_union2 {A B : Finset ℝ} {nA nB : ℕ}
    (hA : A.card ≤ nA) (hB : B.card ≤ nB) : (A ∪ B).card ≤ nA + nB :=
  le_trans (Finset.card_union_le A B) (Nat.add_le_add hA hB)

private lemma s219f_card_union3 {A B C : Finset ℝ} {nA nB nC : ℕ}
    (hA : A.card ≤ nA) (hB : B.card ≤ nB) (hC : C.card ≤ nC) :
    ((A ∪ B) ∪ C).card ≤ nA + nB + nC := by
  have h1 : ((A ∪ B) ∪ C).card ≤ (A ∪ B).card + C.card := Finset.card_union_le _ _
  have h2 : (A ∪ B).card ≤ nA + nB := s219f_card_union2 hA hB
  omega

private lemma s219f_card_union5 {A0 A B C D : Finset ℝ} {nA nB nC nD : ℕ}
    (hA0 : A0.card ≤ 1) (hA : A.card ≤ nA) (hB : B.card ≤ nB) (hC : C.card ≤ nC)
    (hD : D.card ≤ nD) :
    (A0 ∪ (A ∪ (B ∪ (C ∪ D)))).card ≤ 1 + nA + nB + nC + nD := by
  have h1 : (A0 ∪ (A ∪ (B ∪ (C ∪ D)))).card ≤
      A0.card + (A ∪ (B ∪ (C ∪ D))).card := Finset.card_union_le _ _
  have h2 : (A ∪ (B ∪ (C ∪ D))).card ≤ nA + nB + nC + nD := by
    have hb : (A ∪ (B ∪ (C ∪ D))).card ≤ A.card + (B ∪ (C ∪ D)).card :=
      Finset.card_union_le _ _
    have hc : (B ∪ (C ∪ D)).card ≤ B.card + (C ∪ D).card := Finset.card_union_le _ _
    have hd : (C ∪ D).card ≤ C.card + D.card := Finset.card_union_le _ _
    omega
  omega

/-- Two points of the same cell of a finite endpoint set satisfy the same order relations to
every endpoint. -/
private lemma s219f_cell_hcell {R σ : Finset ℝ} {v w : ℝ} (hvR : v ∉ R) (hwR : w ∉ R)
    (hv : R.filter (fun ρ => ρ < v) = σ) (hw : R.filter (fun ρ => ρ < w) = σ) :
    ∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ) := by
  have hlt : ∀ ρ ∈ R, (ρ < v ↔ ρ < w) := by
    intro ρ hρ
    constructor
    · intro h
      have h1 : ρ ∈ R.filter (fun ρ => ρ < v) := Finset.mem_filter.mpr ⟨hρ, h⟩
      rw [hv, ← hw] at h1
      exact (Finset.mem_filter.mp h1).2
    · intro h
      have h1 : ρ ∈ R.filter (fun ρ => ρ < w) := Finset.mem_filter.mpr ⟨hρ, h⟩
      rw [hw, ← hv] at h1
      exact (Finset.mem_filter.mp h1).2
  intro ρ hρ
  constructor
  · constructor
    · intro hle
      by_contra hcon
      push_neg at hcon
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact absurd ((hlt ρ hρ).mp h1) (not_lt.mpr hcon.le)
      · exact hvR (h1 ▸ hρ)
    · intro hle
      by_contra hcon
      push_neg at hcon
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact absurd ((hlt ρ hρ).mpr h1) (not_lt.mpr hcon.le)
      · exact hwR (h1 ▸ hρ)
  · constructor
    · intro hle
      by_contra hcon
      push_neg at hcon
      exact absurd ((hlt ρ hρ).mpr hcon) (not_lt.mpr hle)
    · intro hle
      by_contra hcon
      push_neg at hcon
      exact absurd ((hlt ρ hρ).mp hcon) (not_lt.mpr hle)

/-- A power of `log x` is below `x ^ (11/100)` beyond the explicit threshold
`(400 A / 11) ^ (400 A / 11)`. -/
private lemma s219f_log_pow_le {A x : ℝ} (hA : 0 < A) (hx1 : 1 ≤ x)
    (hx : (400 * A / 11) ^ (400 * A / 11) ≤ x) :
    Real.log x ^ A ≤ x ^ (11 / 100 : ℝ) := by
  have hbase : (0 : ℝ) < 400 * A / 11 := by positivity
  have hδ : (0 : ℝ) < 11 / (400 * A) := by positivity
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hxδ1 : (1 : ℝ) ≤ x ^ (11 / (400 * A)) := Real.one_le_rpow hx1 hδ.le
  have hscale : (400 * A / 11) * (11 / (400 * A)) = 1 := by
    field_simp
  have hxδ : (400 * A / 11 : ℝ) ≤ x ^ (11 / (400 * A)) := by
    by_cases h : (1 : ℝ) ≤ 400 * A / 11
    · calc (400 * A / 11 : ℝ) = (400 * A / 11) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (400 * A / 11) ^ ((400 * A / 11) * (11 / (400 * A))) := by rw [hscale]
        _ = ((400 * A / 11) ^ (400 * A / 11)) ^ (11 / (400 * A)) := by
              rw [Real.rpow_mul hbase.le]
        _ ≤ x ^ (11 / (400 * A)) := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hx hδ.le
    · push_neg at h
      exact le_trans h.le hxδ1
  have hprod1 : (1 : ℝ) ≤ (11 / (400 * A)) * x ^ (11 / (400 * A)) := by
    have h1 : (11 / (400 * A)) * (400 * A / 11) ≤ (11 / (400 * A)) * x ^ (11 / (400 * A)) :=
      mul_le_mul_of_nonneg_left hxδ hδ.le
    have h2 : (11 / (400 * A)) * (400 * A / 11) = 1 := by
      rw [mul_comm]; exact hscale
    rwa [h2] at h1
  have hlog : Real.log x ≤ x ^ (2 * (11 / (400 * A))) := by
    have h1 : Real.log x ≤ x ^ (11 / (400 * A)) / (11 / (400 * A)) :=
      Real.log_le_rpow_div (le_trans zero_le_one hx1) hδ
    have h2 : x ^ (11 / (400 * A)) / (11 / (400 * A)) ≤
        x ^ (2 * (11 / (400 * A))) := by
      rw [div_le_iff₀ hδ]
      have h3 : x ^ (2 * (11 / (400 * A))) * (11 / (400 * A))
          = (x ^ (11 / (400 * A)) * x ^ (11 / (400 * A))) * (11 / (400 * A)) := by
        rw [show (2 : ℝ) * (11 / (400 * A)) = 11 / (400 * A) + 11 / (400 * A) by ring,
          Real.rpow_add hxpos]
      rw [h3]
      have hpx : 0 < x ^ (11 / (400 * A)) := Real.rpow_pos_of_pos hxpos _
      nlinarith [hprod1, hpx]
    linarith
  have hstep : Real.log x ^ A ≤ (x ^ (2 * (11 / (400 * A)))) ^ A :=
    Real.rpow_le_rpow (Real.log_nonneg hx1) hlog hA.le
  have hexp : (2 * (11 / (400 * A))) * A = 11 / 200 := by
    have hA0 : A ≠ 0 := ne_of_gt hA
    field_simp
    ring
  have heq : (x ^ (2 * (11 / (400 * A)))) ^ A = x ^ (11 / 200 : ℝ) := by
    rw [← Real.rpow_mul hxpos.le, hexp]
  have hfin : x ^ (11 / 200 : ℝ) ≤ x ^ (11 / 100 : ℝ) := by
    have h1 : (1 : ℝ) ≤ x ^ (11 / 200 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have h2 : x ^ (11 / 100 : ℝ) = x ^ (11 / 200 : ℝ) * x ^ (11 / 200 : ℝ) := by
      rw [show (11 / 100 : ℝ) = 11 / 200 + 11 / 200 by norm_num, Real.rpow_add hxpos]
    rw [h2]
    nlinarith [Real.rpow_pos_of_pos hxpos (11 / 200 : ℝ)]
  calc Real.log x ^ A ≤ (x ^ (2 * (11 / (400 * A)))) ^ A := hstep
    _ = x ^ (11 / 200 : ℝ) := heq
    _ ≤ x ^ (11 / 100 : ℝ) := hfin

/-- The primes of `Sf` are those of the cells, up to `(|R|+1)(|G|+1)` exceptions. -/
private lemma s219f_cell_count
    {R : Finset ℝ} {G : Finset (Finset ℝ)} {a b : Finset ℝ → ℝ} {Sf : ℝ → Prop} {t : ℝ}
    (ht0 : 0 ≤ t)
    (hR2 : ∀ σ ∈ G, 2 ≤ a σ) (hab : ∀ σ ∈ G, a σ < b σ) (hbt : ∀ σ ∈ G, b σ ≤ t)
    (hS2 : ∀ v, Sf v → 2 < v)
    (hiff : ∀ v ∈ Set.Ioc (2 : ℝ) t, v ∉ (R : Set ℝ) →
      (Sf v ↔ ∃ σ ∈ G, v ∈ Set.Ioc (a σ) (b σ)))
    (huniq : ∀ σ ∈ G, ∀ τ ∈ G, ∀ v : ℝ,
      v ∈ Set.Ioc (a σ) (b σ) → v ∈ Set.Ioc (a τ) (b τ) → σ = τ) :
    |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p : ℕ => Sf (p : ℝ))).card : ℝ) -
      (∑ σ ∈ G, (((Finset.Ioc ⌊a σ⌋₊ ⌊b σ⌋₊).filter Nat.Prime).card : ℝ)))| ≤
      ((R.card + 1) * (G.card + 1) : ℝ) := by
  classical
  set Pr : Finset ℕ := (Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime with hPr
  set A0 : Finset ℕ := Pr.filter (fun p : ℕ => Sf (p : ℝ)) with hA0
  set Rp : Finset ℕ := Pr.filter (fun p : ℕ => (p : ℝ) ∈ (R : Set ℝ)) with hRp
  set B : Finset ℝ → Finset ℕ := fun σ => (Finset.Ioc ⌊a σ⌋₊ ⌊b σ⌋₊).filter Nat.Prime with hB
  have hPrIff : ∀ p : ℕ, p ∈ Pr ↔ p ≤ ⌊t⌋₊ ∧ Nat.Prime p := by
    intro p
    rw [hPr, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Nat.lt_succ_iff.mp h.1, h.2⟩, fun h => ⟨Nat.lt_succ_of_le h.1, h.2⟩⟩
  have hA0Iff : ∀ p : ℕ, p ∈ A0 ↔ (p ≤ ⌊t⌋₊ ∧ Nat.Prime p) ∧ Sf (p : ℝ) := by
    intro p
    rw [hA0, Finset.mem_filter, hPrIff]
  have hRpIff : ∀ p : ℕ, p ∈ Rp ↔ p ∈ Pr ∧ (p : ℝ) ∈ (R : Set ℝ) := by
    intro p; rw [hRp, Finset.mem_filter]
  have hRcard : Rp.card ≤ R.card := by
    have hsub : Rp.image (fun p : ℕ => (p : ℝ)) ⊆ R := by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      exact ((hRpIff p).mp hp).2
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (fun p q h => by exact_mod_cast h)] at hc
  have hBmem : ∀ (σ : Finset ℝ), σ ∈ G → ∀ p : ℕ,
      (p ∈ B σ ↔ ((a σ : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ (b σ : ℝ)) ∧ Nat.Prime p) := by
    intro σ hσG p
    have h0a : (0 : ℝ) ≤ a σ := le_trans (by norm_num) (hR2 σ hσG)
    have h0b : (0 : ℝ) ≤ b σ := le_trans h0a (le_of_lt (hab σ hσG))
    rw [hB, Finset.mem_filter, s219f_nat_Ioc_iff h0a h0b]
  have hBPr : ∀ σ ∈ G, B σ ⊆ Pr := by
    intro σ hσG p hp
    obtain ⟨⟨h1, h2⟩, hprime⟩ := (hBmem σ hσG p).mp hp
    exact (hPrIff p).mpr ⟨Nat.le_floor (le_trans h2 (hbt σ hσG)), hprime⟩
  have hptIoc : ∀ p ∈ A0, (p : ℝ) ∈ Set.Ioc (2 : ℝ) t := by
    intro p hp
    obtain ⟨⟨hle, -⟩, hSf⟩ := (hA0Iff p).mp hp
    exact ⟨hS2 _ hSf, le_trans (by exact_mod_cast hle) (Nat.floor_le ht0)⟩
  have hfwd : ∀ p ∈ A0, (p : ℝ) ∉ (R : Set ℝ) → ∃ σ ∈ G, p ∈ B σ := by
    intro p hp hpR
    obtain ⟨⟨-, hprime⟩, hSf⟩ := (hA0Iff p).mp hp
    obtain ⟨σ, hσG, hvσ⟩ := (hiff _ (hptIoc p hp) hpR).mp hSf
    exact ⟨σ, hσG, (hBmem σ hσG p).mpr ⟨⟨hvσ.1, hvσ.2⟩, hprime⟩⟩
  have hbwd : ∀ (σ : Finset ℝ), σ ∈ G → ∀ p : ℕ, p ∈ B σ → (p : ℝ) ∉ (R : Set ℝ) → p ∈ A0 := by
    intro σ hσG p hpB hpR
    obtain ⟨⟨h1, h2⟩, hprime⟩ := (hBmem σ hσG p).mp hpB
    have hle : p ≤ ⌊t⌋₊ := Nat.le_floor (le_trans h2 (hbt σ hσG))
    have hp2 : (2 : ℝ) < p := lt_of_le_of_lt (hR2 σ hσG) h1
    have hSf : Sf (p : ℝ) := (hiff _ ⟨hp2, le_trans h2 (hbt σ hσG)⟩ hpR).mpr ⟨σ, hσG, ⟨h1, h2⟩⟩
    exact (hA0Iff p).mpr ⟨⟨hle, hprime⟩, hSf⟩
  -- the cells' primes are pairwise disjoint
  have hdisj : ∀ σ ∈ G, ∀ τ ∈ G, σ ≠ τ → Disjoint (B σ \ Rp) (B τ \ Rp) := by
    intro σ hσG τ hτG hne
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨h1, h2⟩ := (hBmem σ hσG p).mp (Finset.mem_sdiff.mp hp).1 |>.1
    obtain ⟨h3, h4⟩ := (hBmem τ hτG p).mp (Finset.mem_sdiff.mp hq).1 |>.1
    exact hne (huniq σ hσG τ hτG _ ⟨h1, h2⟩ ⟨h3, h4⟩)
  have hle1n : A0.card ≤ R.card + ∑ σ ∈ G, (B σ).card := by
    have hsub : A0 ⊆ Rp ∪ G.biUnion (fun σ => B σ) := by
      intro p hp
      by_cases hpRp : p ∈ Rp
      · exact Finset.mem_union_left _ hpRp
      · have hpA0' : p ∈ A0 := hp
        have hpPr : p ∈ Pr := Finset.mem_filter.mp hp |>.1
        have hpR : (p : ℝ) ∉ (R : Set ℝ) := by
          intro hc
          exact hpRp ((hRpIff p).mpr ⟨hpPr, hc⟩)
        obtain ⟨σ, hσG, hpσ⟩ := hfwd p hp hpR
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ, hσG, hpσ⟩)
    have h1 : A0.card ≤ Rp.card + (G.biUnion (fun σ => B σ)).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 : (G.biUnion (fun σ => B σ)).card ≤ ∑ σ ∈ G, (B σ).card := Finset.card_biUnion_le
    have h3 : A0.card ≤ Rp.card + ∑ σ ∈ G, (B σ).card := le_trans h1 (Nat.add_le_add_left h2 _)
    linarith
  have hle2n : (∑ σ ∈ G, (B σ).card) ≤ A0.card + G.card * R.card := by
    have hEach : ∀ σ ∈ G, B σ ⊆ (B σ \ Rp) ∪ Rp := by
      intro σ hσG p hp
      by_cases h : p ∈ Rp
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)
    have hEach2 : ∀ σ ∈ G, (B σ).card ≤ (B σ \ Rp).card + Rp.card := by
      intro σ hσG
      have h := Finset.card_le_card (show B σ ⊆ (B σ \ Rp) ∪ Rp from hEach σ hσG)
      have h' : ((B σ \ Rp) ∪ Rp).card ≤ (B σ \ Rp).card + Rp.card := Finset.card_union_le _ _
      omega
    have hstep1 : (∑ σ ∈ G, (B σ).card) ≤ (∑ σ ∈ G, (B σ \ Rp).card) + G.card * Rp.card := by
      have h := Finset.sum_le_sum hEach2
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h
      exact h
    have hstep2 : (∑ σ ∈ G, (B σ \ Rp).card) ≤ (A0 \ Rp).card := by
      have hdisj' : (↑G : Set (Finset ℝ)).PairwiseDisjoint (fun σ => B σ \ Rp) :=
        fun σ hσ τ hτ hne => hdisj σ hσ τ hτ hne
      have hcard : (G.biUnion (fun σ => B σ \ Rp)).card = ∑ σ ∈ G, (B σ \ Rp).card :=
        Finset.card_biUnion hdisj'
      rw [← hcard]
      refine Finset.card_le_card ?_
      intro p hp
      obtain ⟨σ, hσG, hpσ⟩ := Finset.mem_biUnion.mp hp
      have hpB : p ∈ B σ := (Finset.mem_sdiff.mp hpσ).1
      have hpRp : p ∉ Rp := (Finset.mem_sdiff.mp hpσ).2
      have hpPr : p ∈ Pr := hBPr σ hσG hpB
      have hpR : (p : ℝ) ∉ (R : Set ℝ) := by
        intro hc; exact hpRp ((hRpIff p).mpr ⟨hpPr, hc⟩)
      exact Finset.mem_sdiff.mpr ⟨hbwd σ hσG p hpB hpR, hpRp⟩
    have hstep3 : (A0 \ Rp).card ≤ A0.card := Finset.card_le_card Finset.sdiff_subset
    have hstep4 : G.card * Rp.card ≤ G.card * R.card := Nat.mul_le_mul_left _ hRcard
    calc (∑ σ ∈ G, (B σ).card) ≤ (∑ σ ∈ G, (B σ \ Rp).card) + G.card * Rp.card := hstep1
      _ ≤ A0.card + G.card * R.card := Nat.add_le_add (le_trans hstep2 hstep3) hstep4
  have hA0le : (A0.card : ℝ) ≤ (R.card : ℝ) + ∑ σ ∈ G, ((B σ).card : ℝ) := by
    exact_mod_cast hle1n
  have hSle : (∑ σ ∈ G, ((B σ).card : ℝ)) ≤ (A0.card : ℝ) + (G.card : ℝ) * (R.card : ℝ) := by
    exact_mod_cast hle2n
  have hKR : (R.card : ℝ) ≤ ((R.card + 1) * (G.card + 1) : ℝ) := by
    have h1 : (0 : ℝ) ≤ (R.card : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (G.card : ℝ) := by positivity
    push_cast
    nlinarith
  have hKG : (G.card : ℝ) * (R.card : ℝ) ≤ ((R.card + 1) * (G.card + 1) : ℝ) := by
    have h1 : (0 : ℝ) ≤ (R.card : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (G.card : ℝ) := by positivity
    push_cast
    nlinarith
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

/-- The integral of `1/log` over `Sf` equals the sum over the cells. -/
private lemma s219f_cell_integral
    {R : Finset ℝ} {G : Finset (Finset ℝ)} {a b : Finset ℝ → ℝ} {Sf : ℝ → Prop} {t : ℝ}
    (h2t : 2 ≤ t) (h2 : ∀ σ ∈ G, 2 ≤ a σ) (hab : ∀ σ ∈ G, a σ < b σ)
    (hbt : ∀ σ ∈ G, b σ ≤ t)
    (hiff : ∀ v ∈ Set.Ioc (2 : ℝ) t, v ∉ (R : Set ℝ) →
      (Sf v ↔ ∃ σ ∈ G, v ∈ Set.Ioc (a σ) (b σ)))
    (huniq : ∀ σ ∈ G, ∀ τ ∈ G, ∀ v : ℝ,
      v ∈ Set.Ioc (a σ) (b σ) → v ∈ Set.Ioc (a τ) (b τ) → σ = τ) :
    (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)
      = ∑ σ ∈ G, ∫ v in (a σ)..(b σ), 1 / Real.log v := by
  classical
  have hR0 : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (R : Set ℝ) = 0 :=
    (Finset.finite_toSet R).measure_zero MeasureTheory.volume
  have hae : ∀ᵐ v ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), v ∉ (R : Set ℝ) := by
    rw [← MeasureTheory.measure_eq_zero_iff_ae_notMem]
    exact hR0
  have hlogne : ∀ v ∈ Set.Ioc (2 : ℝ) t, Real.log v ≠ 0 := by
    intro v hv
    exact ne_of_gt (Real.log_pos (by linarith [hv.1]))
  have hpt : ∀ᵐ v ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), v ∈ Set.Ioc (2 : ℝ) t →
      (if Sf v then 1 / Real.log v else 0)
        = ∑ σ ∈ G, (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
    filter_upwards [hae] with v hvR hv
    by_cases hS : Sf v
    · obtain ⟨σ, hσG, hvσ⟩ := (hiff v hv hvR).mp hS
      have hsum : ∑ τ ∈ G, (Set.Ioc (a τ) (b τ)).indicator (fun x : ℝ => 1 / Real.log x) v
          = (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
        refine Finset.sum_eq_single σ ?_ ?_
        · intro τ hτG hτσ
          have hmem : (Set.Ioc (a τ) (b τ)).indicator (fun x : ℝ => 1 / Real.log x) v = 0 := by
            by_contra hcon
            have hvτ : v ∈ Set.Ioc (a τ) (b τ) := by
              by_contra hc
              rw [Set.indicator_of_notMem hc] at hcon
              exact hcon rfl
            exact hτσ (huniq τ hτG σ hσG v hvτ hvσ)
          exact hmem
        · intro hσ
          exact absurd hσG hσ
      rw [ite_eq_left hS, hsum, Set.indicator_of_mem hvσ (fun x : ℝ => 1 / Real.log x)]
    · have hnone : ∀ σ ∈ G, v ∉ Set.Ioc (a σ) (b σ) := by
        intro σ hσG hvσ
        exact hS ((hiff v hv hvR).mpr ⟨σ, hσG, hvσ⟩)
      rw [ite_eq_right hS]
      exact (Finset.sum_eq_zero (fun σ hσ => Set.indicator_of_notMem (hnone σ hσ) _)).symm
  have hIntOn : MeasureTheory.IntegrableOn (fun v : ℝ => 1 / Real.log v)
      (Set.Ioc (2 : ℝ) t) MeasureTheory.volume := by
    have hcont : ContinuousOn (fun v : ℝ => 1 / Real.log v) (Set.uIcc (2 : ℝ) t) := by
      rw [Set.uIcc_of_le h2t]
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · refine Real.continuousOn_log.mono ?_
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hx.1]
      · intro x hx
        exact ne_of_gt (Real.log_pos (by linarith [hx.1]))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2t).mp hcont.intervalIntegrable
  have hInt : ∀ σ ∈ G,
      MeasureTheory.Integrable ((Set.Ioc (a σ) (b σ)).indicator (fun v : ℝ => 1 / Real.log v))
        (MeasureTheory.volume.restrict (Set.Ioc (2 : ℝ) t)) := by
    intro σ hσG
    have hsub : Set.Ioc (a σ) (b σ) ⊆ Set.Ioc (2 : ℝ) t := fun x hx =>
      ⟨lt_of_le_of_lt (h2 σ hσG) hx.1, le_trans hx.2 (hbt σ hσG)⟩
    have h1 : MeasureTheory.Integrable ((Set.Ioc (a σ) (b σ)).indicator (fun v : ℝ => 1 / Real.log v))
        MeasureTheory.volume := (hIntOn.mono_set hsub).integrable_indicator measurableSet_Ioc
    exact h1.mono_measure MeasureTheory.Measure.restrict_le_self
  calc (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)
      = ∫ v in Set.Ioc (2 : ℝ) t, (if Sf v then 1 / Real.log v else 0) :=
        intervalIntegral.integral_of_le h2t
    _ = ∫ v in Set.Ioc (2 : ℝ) t,
          ∑ σ ∈ G, (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
        refine MeasureTheory.integral_congr_ae ?_
        have h : ∀ᵐ v ∂(MeasureTheory.volume.restrict (Set.Ioc (2 : ℝ) t)),
            (if Sf v then 1 / Real.log v else 0)
              = ∑ σ ∈ G, (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v := by
          rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [hpt] with v hv hvt
          exact hv hvt
        exact h
    _ = ∑ σ ∈ G, ∫ v in Set.Ioc (2 : ℝ) t,
          (Set.Ioc (a σ) (b σ)).indicator (fun x : ℝ => 1 / Real.log x) v :=
        MeasureTheory.integral_finsetSum (s := G)
          (f := fun σ x => (Set.Ioc (a σ) (b σ)).indicator (fun y : ℝ => 1 / Real.log y) x) hInt
    _ = ∑ σ ∈ G, ∫ v in (a σ)..(b σ), 1 / Real.log v := by
        refine Finset.sum_congr rfl (fun σ hσ => ?_)
        rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc]
        have hsub : Set.Ioc (a σ) (b σ) ⊆ Set.Ioc (2 : ℝ) t := fun x hx =>
          ⟨lt_of_le_of_lt (h2 σ hσ) hx.1, le_trans hx.2 (hbt σ hσ)⟩
        rw [Set.inter_eq_right.mpr hsub]
        exact (intervalIntegral.integral_of_le (le_of_lt (hab σ hσ))).symm


/-- Auxiliary: the innermost prime count, proved from the cell helpers. -/
private theorem s219f_inner_prime_count_aux
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ∀ p1 p2 p3 : ℕ, p1.Prime → p2.Prime → p3.Prime →
          |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
              s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ) -
            s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)| ≤
          C * (t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) * Real.log x ^ (-A) := by
  intro A hA
  classical
  obtain ⟨CF, hCF⟩ := hpnt A hA
  have hε0 : (0 : ℝ) ≤ ε := le_of_lt hε
  have hc1 : 0 < upperC1 ε := s219f_c1_pos hε8
  have hc4 : 0 < upperC4 ε := s219f_c4_pos hε8
  have hAB : (0 : ℝ) < 400 * A / 11 := by positivity
  have hX0pos : (0 : ℝ) < (400 * A / 11) ^ (400 * A / 11) := Real.rpow_pos_of_pos hAB _
  have hT1 : (0 : ℝ) ≤ (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A := by positivity
  have hT2 : (0 : ℝ) ≤ 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) := by positivity
  set Cc : ℝ := (400 * A / 11) ^ (400 * A / 11) + |CF| +
      (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A +
      206 * ((2 : ℝ) ^ (205 : ℕ) + 1) + 8 with hCcdef
  refine ⟨Cc, fun x hxC t ht1 ht2 p1 p2 p3 hp1 hp2 hp3 => ?_⟩
  have hxC' := hxC
  rw [hCcdef] at hxC'
  have hxX0 : (400 * A / 11) ^ (400 * A / 11) ≤ x := by
    linarith [abs_nonneg CF, hT1, hT2, hX0pos.le, hxC']
  have hx8 : (8 : ℝ) ≤ x := by linarith [abs_nonneg CF, hT1, hT2, hX0pos.le, hxC']
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hp1pos : (0 : ℝ) < (p1 : ℝ) := by exact_mod_cast hp1.pos
  have hp2pos : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2.pos
  have hp3pos : (0 : ℝ) < (p3 : ℝ) := by exact_mod_cast hp3.pos
  have hp1two : (2 : ℝ) ≤ (p1 : ℝ) := by exact_mod_cast hp1.two_le
  have hp2two : (2 : ℝ) ≤ (p2 : ℝ) := by exact_mod_cast hp2.two_le
  have hp3two : (2 : ℝ) ≤ (p3 : ℝ) := by exact_mod_cast hp3.two_le
  set M : ℝ := (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) with hMdef
  have hM8 : (8 : ℝ) ≤ M := by
    have h2p : (0 : ℝ) ≤ (p2 : ℝ) := by linarith
    have h1 := mul_le_mul hp1two hp2two (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ (p1 : ℝ))
    have h2 := mul_le_mul h1 hp3two (by norm_num : (0 : ℝ) ≤ 2)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ (p1 : ℝ)) h2p)
    rw [hMdef]
    calc (8 : ℝ) = (2 * 2) * 2 := by norm_num
      _ ≤ ((p1 : ℝ) * (p2 : ℝ)) * (p3 : ℝ) := h2
  have hM0 : (0 : ℝ) < M := by linarith
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hY1 : (1 : ℝ) ≤ Y := Real.one_le_rpow hx1 (by linarith)
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by linarith) ht1
  have hY2 : (2 : ℝ) ≤ Y := by
    have h1 : (2 : ℝ) ≤ x ^ (11 / 20 : ℝ) := by
      have h2 : (2 : ℝ) ^ (20 / 11 : ℝ) ≤ x := by
        calc (2 : ℝ) ^ (20 / 11 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
          _ ≤ x := by linarith
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ = ((2 : ℝ) ^ (20 / 11 : ℝ)) ^ (11 / 20 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1
              norm_num
        _ ≤ x ^ (11 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    rw [hYdef]
    exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have h2t : (2 : ℝ) ≤ t := by linarith
  have htM1 : t / M ≤ t := by
    rw [div_le_iff₀ hM0]; nlinarith
  let Sf : ℝ → Prop := fun v : ℝ => (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)  v
  have hSfmem : ∀ v : ℝ, Sf v ↔ (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v := fun v => Iff.rfl
  have hSfAdm : ∀ v : ℝ, Sf v ↔ s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v := fun v => Iff.rfl
  clear_value Sf
  have hInner2 : s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) =
      ∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0 := by
    unfold s219fInner
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    by_cases hp : s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) v
    · rw [ite_eq_left hp, ite_eq_left ((hSfAdm v).mpr hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun hq => hp ((hSfAdm v).mp hq))]
  rw [hInner2]
  have hfilt : (((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))) =
      (((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf p4)) := by
    rw [Finset.filter_congr_decidable]
    apply Finset.filter_congr
    intro p4 _
    refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
    exact (hSfAdm p4).symm
  rw [hfilt]
  -- consequences of admissibility, in the `M` notation
  have hadm : ∀ v : ℝ, Sf v → 2 < v ∧ v ≤ t / M ∧ (11 / 100) * Real.log x ≤ Real.log v := by
    intro v hv
    have h := s219f_adm_bounds hε0 hε8 hx1 ht1 hp1pos hp2pos hp3pos hp3two ((hSfmem v).mp hv)
    exact ⟨h.1, by rw [hMdef]; exact h.2.1, h.2.2⟩
  -- the endpoints
  let TH : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5) - ε
  let KS : Finset ℝ := ({Real.log (p1 : ℝ), Real.log (p2 : ℝ)} : Finset ℝ) ∪
    ({Real.log (p3 : ℝ), Real.log (p1 : ℝ) + Real.log (p2 : ℝ)} : Finset ℝ) ∪
    ({Real.log (p1 : ℝ) + Real.log (p3 : ℝ), Real.log (p2 : ℝ) + Real.log (p3 : ℝ)} : Finset ℝ)
  let S3 : Finset ℝ := ({(1 / 2 : ℝ)}) ∪
    ({(1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε,
      (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε} : Finset ℝ)
  let Rs : Finset ℝ := ({(0 : ℝ)}) ∪
    ((S3.product KS).image (fun q : ℝ × ℝ => q.1 / q.2) ∪
      ((KS.product KS).image (fun q : ℝ × ℝ => TH / (2 * q.2 - q.1)) ∪
        (((({TH, -TH} : Finset ℝ).product KS).product KS).image
            (fun q : (ℝ × ℝ) × ℝ => (2 + q.1.1) / (4 * q.1.2 + 3 * q.2)) ∪
          (((({TH, -TH} : Finset ℝ).product KS).product KS).image
            (fun q : (ℝ × ℝ) × ℝ => (2 + q.1.1) / (4 * q.1.2 + q.2))))))
  let R : Finset ℝ := (({(2 : ℝ), Y / M} : Finset ℝ) ∪ ({(t / M), (p3 : ℝ)} : Finset ℝ) ∪
      ({(p3 : ℝ) ^ (1 / upperC1 ε) / M, (p1 : ℝ) ^ (1 / upperC4 ε) / M} : Finset ℝ)) ∪
    Rs.image (fun r : ℝ => Real.exp (1 / r) / M)
  let G : Finset (Finset ℝ) := R.powerset.filter (fun σ =>
    ∃ v : ℝ, v ∉ R ∧ Sf v ∧ R.filter (fun ρ => ρ < v) = σ)
  let Aa : Finset ℝ → ℝ := fun σ => if h : σ.Nonempty then σ.max' h else 0
  let Bb : Finset ℝ → ℝ := fun σ => if h : (R \ σ).Nonempty then (R \ σ).min' h else 0
  have hAeqOf : ∀ σ (h : σ.Nonempty), Aa σ = σ.max' h := by
    intro σ h
    simp only [Aa]
    rw [dif_pos h]
  have hBeqOf : ∀ σ (h : (R \ σ).Nonempty), Bb σ = (R \ σ).min' h := by
    intro σ h
    simp only [Bb]
    rw [dif_pos h]
  -- membership of the fixed endpoints
  have h2R : (2 : ℝ) ∈ R := by simp [R]
  have hYMR : Y / M ∈ R := by simp [R]
  have htMR : t / M ∈ R := by simp [R]
  have hp3R : (p3 : ℝ) ∈ R := by simp [R]
  have hp3c1R : (p3 : ℝ) ^ (1 / upperC1 ε) / M ∈ R := by simp [R]
  have hp1c4R : (p1 : ℝ) ^ (1 / upperC4 ε) / M ∈ R := by simp [R]
  -- membership in `Rs`
  have h0Rs : (0 : ℝ) ∈ Rs := Finset.mem_union_left _ (Finset.mem_singleton_self 0)
  have himg1 : ∀ c ∈ S3, ∀ κ ∈ KS, c / κ ∈ Rs := by
    intro c hc κ hκ
    refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    exact Finset.mem_image.mpr ⟨(c, κ), Finset.mem_product.mpr ⟨hc, hκ⟩, rfl⟩
  have himg2 : ∀ a ∈ KS, ∀ b ∈ KS, TH / (2 * b - a) ∈ Rs := by
    intro a ha b hb
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have himg3 : ∀ c ∈ ({TH, -TH} : Finset ℝ), ∀ a ∈ KS, ∀ b ∈ KS,
      (2 + c) / (4 * a + 3 * b) ∈ Rs := by
    intro c hc a ha b hb
    refine Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_left _ ?_)))
    exact Finset.mem_image.mpr ⟨((c, a), b),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hc, ha⟩, hb⟩, rfl⟩
  have himg4 : ∀ c ∈ ({TH, -TH} : Finset ℝ), ∀ a ∈ KS, ∀ b ∈ KS,
      (2 + c) / (4 * a + b) ∈ Rs := by
    intro c hc a ha b hb
    refine Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_right _ ?_)))
    exact Finset.mem_image.mpr ⟨((c, a), b),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hc, ha⟩, hb⟩, rfl⟩
  have hKSmem : Real.log (p1 : ℝ) ∈ KS ∧ Real.log (p2 : ℝ) ∈ KS ∧ Real.log (p3 : ℝ) ∈ KS ∧
      (Real.log (p1 : ℝ) + Real.log (p2 : ℝ) ∈ KS) ∧
      (Real.log (p1 : ℝ) + Real.log (p3 : ℝ) ∈ KS) ∧
      (Real.log (p2 : ℝ) + Real.log (p3 : ℝ) ∈ KS) := by
    refine ⟨by simp [KS], by simp [KS], by simp [KS], by simp [KS], by simp [KS], by simp [KS]⟩
  have hfacR : ∀ r ∈ Rs, Real.exp (1 / r) / M ∈ R := by
    intro r hr
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)

  -- structural facts about a cell of the family
  have hCell : ∀ σ ∈ G, σ ⊆ R ∧ σ.Nonempty ∧ (R \ σ).Nonempty ∧
      (2 ≤ Aa σ ∧ Aa σ < Bb σ ∧ Bb σ ≤ t ∧ Bb σ ≤ t / M ∧
        (11 / 100) * Real.log x ≤ Real.log (Bb σ)) := by
    intro σ hσG
    obtain ⟨hpow, w, hwR, hwS, hwσ⟩ := Finset.mem_filter.mp hσG
    obtain ⟨hw2, hwtM, hwlog⟩ := hadm w hwS
    have hσR : σ ⊆ R := Finset.mem_powerset.mp hpow
    have h2in : (2 : ℝ) ∈ R.filter (fun ρ => ρ < w) := Finset.mem_filter.mpr ⟨h2R, hw2⟩
    have htMsdiff : t / M ∈ R \ σ := by
      refine Finset.mem_sdiff.mpr ⟨htMR, ?_⟩
      rw [← hwσ]
      exact fun hc => absurd (Finset.mem_filter.mp hc).2 (not_lt.mpr hwtM)
    have h2inσ : (2 : ℝ) ∈ σ := hwσ ▸ h2in
    have hσne : σ.Nonempty := ⟨2, h2inσ⟩
    have hσne' : (R \ σ).Nonempty := ⟨t / M, htMsdiff⟩
    have hAeq : Aa σ = σ.max' hσne := hAeqOf σ hσne
    have hBeq : Bb σ = (R \ σ).min' hσne' := hBeqOf σ hσne'
    have hwcell : w ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') :=
      (s219f_cell_iff hσR hσne hσne').mp hwσ
    have h2A : 2 ≤ Aa σ := by
      rw [hAeq]
      exact σ.le_max' 2 h2inσ
    have hABlt : Aa σ < Bb σ := by
      rw [hAeq, hBeq]; exact lt_of_lt_of_le hwcell.1 hwcell.2
    have hBtM : Bb σ ≤ t / M := by
      rw [hBeq]
      exact (R \ σ).min'_le (t / M) htMsdiff
    have hBt : Bb σ ≤ t := le_trans hBtM htM1
    have hlogB : (11 / 100) * Real.log x ≤ Real.log (Bb σ) := by
      have h1 : w ≤ Bb σ := by rw [hBeq]; exact hwcell.2
      have h2 : Real.log w ≤ Real.log (Bb σ) := Real.log_le_log (by linarith) h1
      linarith
    exact ⟨hσR, hσne, hσne', h2A, hABlt, hBt, hBtM, hlogB⟩
  -- the cell of a point of `Sf`, and vice versa
  have hiff : ∀ v ∈ Set.Ioc (2 : ℝ) t, v ∉ (R : Set ℝ) →
      (Sf v ↔ ∃ σ ∈ G, v ∈ Set.Ioc (Aa σ) (Bb σ)) := by
    intro v hv hvR
    constructor
    · intro hS
      obtain ⟨hv2, hvtM, hvlog⟩ := hadm v hS
      have hσR : R.filter (fun ρ => ρ < v) ⊆ R := Finset.filter_subset _ _
      have hσne : (R.filter (fun ρ => ρ < v)).Nonempty :=
        ⟨2, Finset.mem_filter.mpr ⟨h2R, hv2⟩⟩
      have hσne' : (R \ R.filter (fun ρ => ρ < v)).Nonempty := by
        refine ⟨t / M, Finset.mem_sdiff.mpr ⟨htMR, ?_⟩⟩
        exact fun hc => absurd (Finset.mem_filter.mp hc).2 (not_lt.mpr hvtM)
      have hcellmem : v ∈ Set.Ioc ((R.filter (fun ρ => ρ < v)).max' hσne)
          ((R \ R.filter (fun ρ => ρ < v)).min' hσne') :=
        (s219f_cell_iff hσR hσne hσne').mp rfl
      refine ⟨R.filter (fun ρ => ρ < v),
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hσR, v, hvR, hS, rfl⟩, ?_⟩
      have hAeq : Aa (R.filter (fun ρ => ρ < v)) = (R.filter (fun ρ => ρ < v)).max' hσne :=
        hAeqOf _ hσne
      have hBeq : Bb (R.filter (fun ρ => ρ < v)) =
          (R \ R.filter (fun ρ => ρ < v)).min' hσne' := hBeqOf _ hσne'
      rwa [hAeq, hBeq]
    · rintro ⟨σ, hσG, hvcell⟩
      obtain ⟨hσR, hσne, hσne', h2A, hABlt, hBt, hBtM', hlogB⟩ := hCell σ hσG
      obtain ⟨-, w, hwR, hwS, hwσ⟩ := Finset.mem_filter.mp hσG
      have hAeq : Aa σ = σ.max' hσne := hAeqOf σ hσne
      have hBeq : Bb σ = (R \ σ).min' hσne' := hBeqOf σ hσne'
      have hvcell' : v ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') := by
        rwa [hAeq, hBeq] at hvcell
      have hrel := s219f_cell_hcell hvR hwR
        ((s219f_cell_iff hσR hσne hσne').mpr hvcell') hwσ
      have hwY : Y < M * w := ((hSfmem w).mp hwS).1
      have hw1 : 1 < M * w := lt_of_le_of_lt hY1 hwY
      have hv1 : 1 < M * v := by
        have hv2 : (2 : ℝ) < v := lt_of_le_of_lt h2A (by rw [hAeq]; exact hvcell'.1)
        nlinarith
      have key := s219f_adm_sat (R := R) (Rs := Rs) (KS := KS) (ε := ε) (x := x) (t := t)
        (p1 := (p1 : ℝ)) (p2 := (p2 : ℝ)) (p3 := (p3 : ℝ)) (v := v) (w := w)
        hM0 hc1 hc4 hp1pos hp3pos hv1 hw1 hrel hfacR h0Rs himg1 himg2 himg3 himg4
        hKSmem.1 hKSmem.2.1 hKSmem.2.2.1 hKSmem.2.2.2.1 hKSmem.2.2.2.2.1 hKSmem.2.2.2.2.2
        hYMR htMR hp3c1R hp1c4R hp3R
      exact (hSfmem v).mpr (key.mpr ((hSfmem w).mp hwS))
  -- uniqueness of the cell
  have huniq : ∀ σ ∈ G, ∀ τ ∈ G, ∀ v : ℝ,
      v ∈ Set.Ioc (Aa σ) (Bb σ) → v ∈ Set.Ioc (Aa τ) (Bb τ) → σ = τ := by
    intro σ hσG τ hτG v hvσ hvτ
    obtain ⟨hσR, hσne, hσne', -⟩ := hCell σ hσG
    obtain ⟨hτR, hτne, hτne', -⟩ := hCell τ hτG
    have hvσ' : v ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') := by
      rwa [hAeqOf σ hσne, hBeqOf σ hσne'] at hvσ
    have hvτ' : v ∈ Set.Ioc (τ.max' hτne) ((R \ τ).min' hτne') := by
      rwa [hAeqOf τ hτne, hBeqOf τ hτne'] at hvτ
    rw [← (s219f_cell_iff hσR hσne hσne').mpr hvσ',
      (s219f_cell_iff hτR hτne hτne').mpr hvτ']
  -- the two abstract lemmas
  have hcnt := s219f_cell_count (R := R) (G := G) (a := Aa) (b := Bb) (Sf := Sf) (t := t)
    (le_of_lt ht0) (fun σ hσ => (hCell σ hσ).2.2.2.1)
    (fun σ hσ => (hCell σ hσ).2.2.2.2.1) (fun σ hσ => (hCell σ hσ).2.2.2.2.2.1)
    (fun v hv => (hadm v hv).1) hiff huniq
  have hint := s219f_cell_integral (R := R) (G := G) (a := Aa) (b := Bb) (Sf := Sf) (t := t)
    h2t (fun σ hσ => (hCell σ hσ).2.2.2.1)
    (fun σ hσ => (hCell σ hσ).2.2.2.2.1) (fun σ hσ => (hCell σ hσ).2.2.2.2.2.1) hiff huniq
  -- the error of a single cell
  have herr : ∀ σ ∈ G, |(((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ) -
      ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v| ≤
      |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
    intro σ hσG
    obtain ⟨-, -, -, h2A, hABlt, -, hBtM, hlogB⟩ := hCell σ hσG
    have hBb2 : (2 : ℝ) < Bb σ := lt_of_le_of_lt (by norm_num) (lt_of_le_of_lt h2A hABlt)
    have hlogpos : 0 < Real.log (Bb σ) := Real.log_pos (by linarith)
    have hL0 : (0 : ℝ) < (11 / 100) * Real.log x := by nlinarith
    have hBb0 : (0 : ℝ) ≤ Bb σ := by linarith
    have hlogA0 : (0 : ℝ) ≤ Real.log (Bb σ) ^ (-A) := Real.rpow_nonneg hlogpos.le _
    have hQ : (11 / 100 : ℝ) ^ (-A) = (100 / 11 : ℝ) ^ A := by
      rw [show (11 / 100 : ℝ) = (100 / 11)⁻¹ by norm_num,
        Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 100 / 11),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 100 / 11)]
      simp
    have hpow : Real.log (Bb σ) ^ (-A) ≤ (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
      have h1 : Real.log (Bb σ) ^ (-A) ≤ ((11 / 100) * Real.log x) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos hL0 hlogB (by linarith)
      have h2 : ((11 / 100) * Real.log x) ^ (-A) =
          (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
        rw [Real.mul_rpow (by norm_num) hlogx.le, hQ]
      rwa [h2] at h1
    have hmain := hCF (Aa σ) (Bb σ) h2A hABlt.le
    have hstep1 : CF * (Bb σ) * Real.log (Bb σ) ^ (-A) ≤
        |CF| * (Bb σ) * Real.log (Bb σ) ^ (-A) := by
      have h1 : CF * ((Bb σ) * Real.log (Bb σ) ^ (-A)) ≤
          |CF| * ((Bb σ) * Real.log (Bb σ) ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_abs_self CF) (mul_nonneg hBb0 hlogA0)
      calc CF * (Bb σ) * Real.log (Bb σ) ^ (-A)
          = CF * ((Bb σ) * Real.log (Bb σ) ^ (-A)) := by ring
        _ ≤ |CF| * ((Bb σ) * Real.log (Bb σ) ^ (-A)) := h1
        _ = |CF| * (Bb σ) * Real.log (Bb σ) ^ (-A) := by ring
    have hstep2 : |CF| * (Bb σ) * Real.log (Bb σ) ^ (-A) ≤
        |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
      have h1 : (Bb σ) * Real.log (Bb σ) ^ (-A) ≤
          (t / M) * ((100 / 11 : ℝ) ^ A * Real.log x ^ (-A)) :=
        mul_le_mul hBtM hpow (Real.rpow_nonneg hlogpos.le _) (le_trans hBb0 hBtM)
      calc |CF| * (Bb σ) * Real.log (Bb σ) ^ (-A)
          = |CF| * ((Bb σ) * Real.log (Bb σ) ^ (-A)) := by ring
        _ ≤ |CF| * ((t / M) * ((100 / 11 : ℝ) ^ A * Real.log x ^ (-A))) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg CF)
        _ = |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by ring
    exact le_trans hmain (le_trans hstep1 hstep2)
  -- the number of cells
  have hRcard205 : R.card ≤ 205 := by
    have hpair : ∀ a b : ℝ, ({a, b} : Finset ℝ).card ≤ 2 := by
      intro a b
      have h := Finset.card_insert_le a ({b} : Finset ℝ)
      have h2 : ({b} : Finset ℝ).card = 1 := Finset.card_singleton b
      omega
    have hsingle : ∀ a : ℝ, ({a} : Finset ℝ).card ≤ 1 := by
      intro a; rw [Finset.card_singleton]
    have hbase : ((({(2 : ℝ), Y / M} : Finset ℝ) ∪ ({(t / M), (p3 : ℝ)} : Finset ℝ) ∪
        ({(p3 : ℝ) ^ (1 / upperC1 ε) / M, (p1 : ℝ) ^ (1 / upperC4 ε) / M} : Finset ℝ))).card ≤ 6 :=
      s219f_card_union3 (hpair _ _) (hpair _ _) (hpair _ _)
    have hS3c : S3.card ≤ 3 := by
      simp only [S3]
      exact s219f_card_union2 (hsingle (1 / 2)) (hpair _ _)
    have hKSc : KS.card ≤ 6 := by
      simp only [KS]
      exact s219f_card_union3 (hpair _ _) (hpair _ _) (hpair _ _)
    have hprod1 : ((S3.product KS).image (fun q : ℝ × ℝ => q.1 / q.2)).card ≤ 18 := by
      refine le_trans Finset.card_image_le ?_
      have hc : (S3.product KS).card = S3.card * KS.card := Finset.card_product S3 KS
      rw [hc]
      nlinarith [hS3c, hKSc]
    have hprod2 : ((KS.product KS).image (fun q : ℝ × ℝ => TH / (2 * q.2 - q.1))).card ≤ 36 := by
      refine le_trans Finset.card_image_le ?_
      have hc : (KS.product KS).card = KS.card * KS.card := Finset.card_product KS KS
      rw [hc]
      nlinarith [hKSc]
    have hinner : (({TH, -TH} : Finset ℝ).product KS).card ≤ 12 := by
      have hc : (({TH, -TH} : Finset ℝ).product KS).card =
          ({TH, -TH} : Finset ℝ).card * KS.card := Finset.card_product _ _
      rw [hc]
      nlinarith [hpair TH (-TH), hKSc]
    have hprod3 : (((({TH, -TH} : Finset ℝ).product KS).product KS).image
        (fun q : (ℝ × ℝ) × ℝ => (2 + q.1.1) / (4 * q.1.2 + 3 * q.2))).card ≤ 72 := by
      refine le_trans Finset.card_image_le ?_
      have hc : ((({TH, -TH} : Finset ℝ).product KS).product KS).card =
          (({TH, -TH} : Finset ℝ).product KS).card * KS.card := Finset.card_product _ _
      rw [hc]
      nlinarith [hinner, hKSc]
    have hprod4 : (((({TH, -TH} : Finset ℝ).product KS).product KS).image
        (fun q : (ℝ × ℝ) × ℝ => (2 + q.1.1) / (4 * q.1.2 + q.2))).card ≤ 72 := by
      refine le_trans Finset.card_image_le ?_
      have hc : ((({TH, -TH} : Finset ℝ).product KS).product KS).card =
          (({TH, -TH} : Finset ℝ).product KS).card * KS.card := Finset.card_product _ _
      rw [hc]
      nlinarith [hinner, hKSc]
    have hRsc : Rs.card ≤ 199 := by
      simp only [Rs]
      exact s219f_card_union5 (A0 := ({(0 : ℝ)})) (hsingle 0) hprod1 hprod2 hprod3 hprod4
    have himgc : (Rs.image (fun r : ℝ => Real.exp (1 / r) / M)).card ≤ Rs.card :=
      Finset.card_image_le
    have hunion := Finset.card_union_le
      (({(2 : ℝ), Y / M} : Finset ℝ) ∪ ({(t / M), (p3 : ℝ)} : Finset ℝ) ∪
        ({(p3 : ℝ) ^ (1 / upperC1 ε) / M, (p1 : ℝ) ^ (1 / upperC4 ε) / M} : Finset ℝ))
      (Rs.image (fun r : ℝ => Real.exp (1 / r) / M))
    simp only [R]
    omega
  have hGc : G.card ≤ 2 ^ (205 : ℕ) := by
    have h1 : G.card ≤ R.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : R.powerset.card = 2 ^ R.card := Finset.card_powerset R
    have h3 : 2 ^ R.card ≤ 2 ^ (205 : ℕ) := Nat.pow_le_pow_right (by norm_num : 0 < 2) hRcard205
    omega
  -- the sum of the cell errors
  have hsumErr : |(∑ σ ∈ G, (((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ)) -
      ∑ σ ∈ G, ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v| ≤
      (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A)) := by
    have hE0 : (0 : ℝ) ≤ |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) := by
      have h1 : (0 : ℝ) < t / M := by positivity
      have h2 : (0 : ℝ) < Real.log x ^ (-A) := Real.rpow_pos_of_pos hlogx _
      have h3 : (0 : ℝ) < (100 / 11 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) A
      positivity
    have hrew : (∑ σ ∈ G, (((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ)) -
        ∑ σ ∈ G, ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v
        = ∑ σ ∈ G, ((((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ) -
            ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v) := (Finset.sum_sub_distrib _ _).symm
    rw [hrew]
    have hGcast : (G.card : ℝ) ≤ (2 : ℝ) ^ (205 : ℕ) := by exact_mod_cast hGc
    calc |(∑ σ ∈ G, ((((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ) -
            ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v))|
        ≤ ∑ σ ∈ G, |(((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ) -
            ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ ∈ G, |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) :=
          Finset.sum_le_sum (fun σ hσ => herr σ hσ)
      _ = G.card * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right hGcast hE0

  -- the target count differs from the count over `Sf` by at most two primes
  have hA1 : |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))).card : ℕ) : ℝ) -
      (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => Sf (p4 : ℝ))).card : ℕ) : ℝ)| ≤ 2 := by
    set A0 : Finset ℕ := ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
      (fun p4 : ℕ => Sf (p4 : ℝ)) with hA0def
    set A1 : Finset ℕ := ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
      (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ)) with hA1def
    have hsub : A1 ⊆ A0 := by
      intro p hp
      obtain ⟨hpPr, h1, h2, hSf⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpPr, hSf⟩
    have hc1 : A1.card ≤ A0.card := Finset.card_le_card hsub
    have hsub2 : A0 ⊆ A1 ∪ {p1, p2} := by
      intro p hp
      obtain ⟨hpPr, hSf⟩ := Finset.mem_filter.mp hp
      by_cases h : p ≠ p1 ∧ p ≠ p2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpPr, h.1, h.2, hSf⟩)
      · rcases not_and_or.mp h with h1 | h2
        · rw [not_not] at h1
          exact Finset.mem_union_right _ (by rw [h1]; simp)
        · rw [not_not] at h2
          exact Finset.mem_union_right _ (by rw [h2]; simp)
    have hc2 : A0.card ≤ A1.card + 2 := by
      have h1 : A0.card ≤ (A1 ∪ {p1, p2} : Finset ℕ).card := Finset.card_le_card hsub2
      have h3 : (A1 ∪ {p1, p2} : Finset ℕ).card ≤ A1.card + ({p1, p2} : Finset ℕ).card :=
        Finset.card_union_le _ _
      have h4 : ({p1, p2} : Finset ℕ).card ≤ 2 := by
        have h5 := Finset.card_insert_le p1 ({p2} : Finset ℕ)
        rw [Finset.card_singleton] at h5
        omega
      omega
    have e1 : (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))).card : ℕ) : ℝ) = (A1.card : ℝ) := by
      rw [hA1def]
    have e2 : (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => Sf (p4 : ℝ))).card : ℕ) : ℝ) = (A0.card : ℝ) := by
      rw [hA0def]
    have hlo : ((A1.card : ℝ) - (A0.card : ℝ)) ≥ -2 := by
      have hh : (A0.card : ℝ) ≤ (A1.card : ℝ) + 2 := by exact_mod_cast hc2
      linarith only [hh]
    have hhi : (A1.card : ℝ) - (A0.card : ℝ) ≤ 2 := by
      have hh : (A1.card : ℝ) ≤ (A0.card : ℝ) := by exact_mod_cast hc1
      linarith only [hh]
    rw [e1, e2]
    exact abs_le.mpr ⟨hlo, hhi⟩
  -- triangle inequality for four steps
  have htri : ∀ a b c d e B1 B2 B3 B4 : ℝ, |a - b| ≤ B1 → |b - c| ≤ B2 → |c - d| ≤ B3 →
      |d - e| ≤ B4 → |a - e| ≤ B1 + B2 + B3 + B4 := by
    intro a b c d e B1 B2 B3 B4 r1 r2 r3 r4
    have q1 := abs_sub_le a b e
    have q2 := abs_sub_le b c e
    have q3 := abs_sub_le c d e
    linarith
  have hE0 : (0 : ℝ) ≤ |CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg CF) (by positivity))
      (Real.rpow_nonneg (by norm_num) A)) (Real.rpow_nonneg hlogx.le _)
  -- the cell error sum dominates the count difference
  have hK1b : ((R.card + 1) * (G.card + 1) : ℝ) ≤ 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) :=
    s219f_card_bound (m := R.card) (k := G.card) (by omega) (by omega)
  -- the bound without the absorption
  have hAbs : |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))).card : ℕ) : ℝ) -
      (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)| ≤
      2 + 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) +
        (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A)) := by
    have hlast : |(∑ σ ∈ G, ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v) -
        (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)| ≤ 0 := by
      have hI : (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0)
          = ∑ σ ∈ G, ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v := by
        exact hint
      rw [hI]
      simp
    have hstep := htri
      (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))).card : ℕ) : ℝ)
      (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => Sf (p4 : ℝ))).card : ℕ) : ℝ)
      (∑ σ ∈ G, (((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ))
      (∑ σ ∈ G, ∫ v in (Aa σ)..(Bb σ), 1 / Real.log v)
      ((∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0))
      2 ((R.card + 1) * (G.card + 1))
      ((2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A))) 0
      hA1 hcnt hsumErr hlast
    linarith
  -- the final absorption
  by_cases hne : ∃ v : ℝ, Sf v
  · obtain ⟨v0, hv0⟩ := hne
    obtain ⟨hv02, hv0tM, hv0log⟩ := hadm v0 hv0
    have hXt : x ^ (11 / 100 : ℝ) ≤ t / M := by
      have hpos : (0 : ℝ) < t / M := by linarith
      have h1 : Real.log (x ^ (11 / 100 : ℝ)) ≤ Real.log (t / M) := by
        rw [Real.log_rpow hx0]
        refine le_trans ?_ (Real.log_le_log (by linarith) hv0tM)
        linarith only [hv0log]
      calc x ^ (11 / 100 : ℝ) = Real.exp (Real.log (x ^ (11 / 100 : ℝ))) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log (t / M)) := Real.exp_le_exp.mpr h1
        _ = t / M := Real.exp_log hpos
    have hXA : Real.log x ^ A ≤ x ^ (11 / 100 : ℝ) := s219f_log_pow_le hA hx1 hxX0
    set X : ℝ := (t / M) * Real.log x ^ (-A) with hXdef
    have hX1 : (1 : ℝ) ≤ X := by
      have hpA : (0 : ℝ) < Real.log x ^ A := Real.rpow_pos_of_pos hlogx A
      have hneg : Real.log x ^ (-A) = (Real.log x ^ A)⁻¹ := Real.rpow_neg hlogx.le A
      rw [hXdef, hneg, ← div_eq_mul_inv, le_div_iff₀ hpA, one_mul]
      exact le_trans hXA hXt
    have hX0'' : (0 : ℝ) ≤ X := by linarith
    refine le_trans hAbs ?_
    have hfin : 2 + 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) +
        (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A))
        ≤ Cc * (t / M) * Real.log x ^ (-A) := by
      have hCe : Cc * (t / M) * Real.log x ^ (-A) =
          (400 * A / 11) ^ (400 * A / 11) * X + |CF| * X +
          (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A * X +
          206 * ((2 : ℝ) ^ (205 : ℕ) + 1) * X + 8 * X := by
        rw [hCcdef, hXdef]; ring
      have hE1 : (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A))
          ≤ (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A * X := by
        have hK0 : (0 : ℝ) ≤ (2 : ℝ) ^ (205 : ℕ) := by positivity
        have hA1' : |CF| ≤ |CF| + 1 := by linarith
        have hQ0 : (0 : ℝ) ≤ (100 / 11 : ℝ) ^ A := Real.rpow_nonneg (by norm_num) A
        have h4 : (0 : ℝ) ≤ (100 / 11 : ℝ) ^ A * X := mul_nonneg hQ0 hX0''
        calc (2 : ℝ) ^ (205 : ℕ) * (|CF| * (t / M) * (100 / 11 : ℝ) ^ A * Real.log x ^ (-A))
            = (2 : ℝ) ^ (205 : ℕ) * |CF| * ((100 / 11 : ℝ) ^ A * X) := by
              rw [hXdef]; ring
          _ ≤ (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * ((100 / 11 : ℝ) ^ A * X) := by
              refine mul_le_mul_of_nonneg_right ?_ h4
              exact mul_le_mul_of_nonneg_left hA1' hK0
          _ = (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A * X := by ring
      have hstep1 : (2 : ℝ) ≤ 8 * X := by linarith
      have hstep2 : 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) ≤
          206 * ((2 : ℝ) ^ (205 : ℕ) + 1) * X := by
        have h0 : (0 : ℝ) ≤ 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) := by positivity
        nlinarith
      have hz1 : (0 : ℝ) ≤ (400 * A / 11) ^ (400 * A / 11) * X := by
        have := hX0pos
        positivity
      have hz2 : (0 : ℝ) ≤ |CF| * X := by
        have := abs_nonneg CF
        positivity
      rw [hCe]
      linarith [hE1, hstep1, hstep2, hz1, hz2]
    exact hfin
  · push_neg at hne
    have hI0 : (∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0) = 0 := by
      refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall (fun v _ => ?_))
      exact ite_eq_right (hne v)
    have hc0 : (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
        (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))).card : ℕ) : ℝ) = 0 := by
      have hempty : (((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter
          (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧ Sf (p4 : ℝ))) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr ?_
        intro p hp
        exact hne (p : ℝ) (Finset.mem_filter.mp hp).2.2.2
      rw [hempty]
      simp
    rw [hc0, hI0]
    simp only [sub_zero, abs_zero]
    have hC0 : (0 : ℝ) ≤ Cc := by
      rw [hCcdef]
      have h1 : (0 : ℝ) ≤ (400 * A / 11) ^ (400 * A / 11) := hX0pos.le
      have h2 : (0 : ℝ) ≤ |CF| := abs_nonneg CF
      have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ (205 : ℕ) * (|CF| + 1) * (100 / 11 : ℝ) ^ A := by
        positivity
      have h4 : (0 : ℝ) ≤ 206 * ((2 : ℝ) ^ (205 : ℕ) + 1) := by positivity
      linarith
    have h5 : (0 : ℝ) ≤ t / M := by positivity
    have h6 : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx.le _
    exact mul_nonneg (mul_nonneg hC0 h5) h6

private lemma s219f_rpow_prod {m a b c d : ℝ} (hm0 : 0 < m) (hs : a + b + c + d = 1) :
    m ^ a * m ^ b * m ^ c * m ^ d = m := by
  rw [← Real.rpow_add hm0 a b, ← Real.rpow_add hm0 (a + b) c,
    ← Real.rpow_add hm0 (a + b + c) d, hs, Real.rpow_one]

/-- The change of variables transports every condition of `(fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v)` to the exponent triple. -/
private lemma s219f_adm_rpow {ε x t m a b c d : ℝ} (hm : 1 < m) (hs : a + b + c + d = 1) :
    (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (m ^ a) (m ^ b) (m ^ c) (m ^ d) ↔
      (x ^ (11 / 20 + ε) < m ∧ m ≤ t ∧ upperC1 ε ≤ c ∧ c < b ∧ b < a ∧ a < upperC4 ε ∧
        ¬ upperPrimeCovered ε a b c ∧ c < d) := by
  have hm0 : 0 < m := by linarith
  have hσ : (0 : ℝ) < Real.log m := Real.log_pos hm
  have hprod := s219f_rpow_prod hm0 hs
  have hdiv : ∀ y : ℝ, Real.log (m ^ y) / Real.log m = y := by
    intro y
    rw [Real.log_rpow hm0 y, mul_div_cancel_right₀ _ hσ.ne']
  have key : ∀ {y z : ℝ}, m ^ y ≤ m ^ z ↔ y ≤ z := by
    intro y z
    constructor
    · intro h
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hm0 y) h
      rw [Real.log_rpow hm0, Real.log_rpow hm0] at h1
      exact le_of_mul_le_mul_right h1 hσ
    · intro h
      exact Real.rpow_le_rpow_of_exponent_le hm.le h
  have key' : ∀ {y z : ℝ}, m ^ y < m ^ z ↔ y < z := by
    intro y z
    constructor
    · intro h
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hm0 y) h
      rw [Real.log_rpow hm0, Real.log_rpow hm0] at h1
      exact lt_of_mul_lt_mul_right h1 hσ.le
    · intro h
      exact Real.rpow_lt_rpow_of_exponent_lt hm h
  try dsimp only
  rw [hprod, hdiv a, hdiv b, hdiv c]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr key (and_congr key'
    (and_congr key' (and_congr key' (and_congr Iff.rfl key'))))))

/-- The Jacobian identity: the volume weight of the substitution
`(a, b, c, m) ↦ (m^a, m^b, m^c, m^(1-a-b-c))` turns the four logarithmic weights into
`1 / (a b c d log m)`. -/
private lemma s219f_jac {m a b c d : ℝ} (hm : 1 < m) (hs : a + b + c + d = 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    1 / (Real.log (m ^ a) * Real.log (m ^ b) * Real.log (m ^ c) * Real.log (m ^ d)) *
        Real.log m ^ 3 = 1 / (a * b * c * d) * (1 / Real.log m) := by
  have hm0 : 0 < m := by linarith
  have hσ : Real.log m ≠ 0 := (Real.log_pos hm).ne'
  have hσ4 : (Real.log m) ^ 4 ≠ 0 := pow_ne_zero 4 hσ
  have habcd : a * b * c * d ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne') hd.ne'
  have e1 : Real.log (m ^ a) = a * Real.log m := Real.log_rpow hm0 a
  have e2 : Real.log (m ^ b) = b * Real.log m := Real.log_rpow hm0 b
  have e3 : Real.log (m ^ c) = c * Real.log m := Real.log_rpow hm0 c
  have e4 : Real.log (m ^ d) = d * Real.log m := Real.log_rpow hm0 d
  rw [e1, e2, e3, e4, div_mul_eq_mul_div]
  field_simp

/-- Aggregation of the prime-counting input over `n` intervals: the total error in
counting primes in a finite family of intervals of `[2, T]` is at most `n` times the
single-interval error at the largest endpoint, provided every right endpoint is at least
`exp L`. This is the form in which the outer sums `s219f_outer_sum_p3/p2/p1` consume the
prime-counting hypothesis. -/
private lemma s219f_prime_count_intervals
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a b : ℕ → ℝ) (T L : ℝ), 2 ≤ T → 0 < L →
      (∀ i < n, 2 ≤ a i ∧ a i ≤ b i ∧ b i ≤ T ∧ L ≤ Real.log (b i)) →
      |(∑ i ∈ Finset.range n,
          ((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ)) -
        ∑ i ∈ Finset.range n, ∫ w in (a i)..(b i), 1 / Real.log w| ≤
      C * (n : ℝ) * T * L ^ (-A) := by
  obtain ⟨CF, hCF⟩ := hpnt A hA
  refine ⟨|CF|, abs_nonneg CF, fun n a b T L hT hL h => ?_⟩
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have habs : (0 : ℝ) ≤ |CF| := abs_nonneg CF
  have h1 : ∀ i ∈ Finset.range n,
      |((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
        ∫ w in (a i)..(b i), 1 / Real.log w| ≤ |CF| * T * L ^ (-A) := by
    intro i hi
    obtain ⟨h2, h3, h4, h5⟩ := h i (Finset.mem_range.mp hi)
    have h6 : Real.log (b i) ^ (-A) ≤ L ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hL h5 (by linarith)
    have h7 : (0 : ℝ) ≤ Real.log (b i) ^ (-A) :=
      Real.rpow_nonneg (le_trans hL.le h5) _
    have hb0 : (0 : ℝ) ≤ b i := by linarith
    have h8 : (0 : ℝ) ≤ (b i) * Real.log (b i) ^ (-A) := mul_nonneg hb0 h7
    have h9 : (b i) * Real.log (b i) ^ (-A) ≤ T * L ^ (-A) :=
      mul_le_mul h4 h6 h7 hT0
    have h10 : CF * (b i) * Real.log (b i) ^ (-A) ≤ |CF| * (b i) * Real.log (b i) ^ (-A) := by
      have h11 : CF * ((b i) * Real.log (b i) ^ (-A)) ≤
          |CF| * ((b i) * Real.log (b i) ^ (-A)) :=
        mul_le_mul_of_nonneg_right (le_abs_self CF) h8
      calc CF * (b i) * Real.log (b i) ^ (-A)
          = CF * ((b i) * Real.log (b i) ^ (-A)) := by ring
        _ ≤ |CF| * ((b i) * Real.log (b i) ^ (-A)) := h11
        _ = |CF| * (b i) * Real.log (b i) ^ (-A) := by ring
    have h12 : |CF| * (b i) * Real.log (b i) ^ (-A) ≤ |CF| * T * L ^ (-A) := by
      have := mul_le_mul_of_nonneg_left h9 habs
      calc |CF| * (b i) * Real.log (b i) ^ (-A)
          = |CF| * ((b i) * Real.log (b i) ^ (-A)) := by ring
        _ ≤ |CF| * (T * L ^ (-A)) := this
        _ = |CF| * T * L ^ (-A) := by ring
    exact le_trans (hCF (a i) (b i) h2 h3) (le_trans h10 h12)
  have hsum : (∑ i ∈ Finset.range n,
        ((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ)) -
      ∑ i ∈ Finset.range n, ∫ w in (a i)..(b i), 1 / Real.log w
      = ∑ i ∈ Finset.range n,
          (((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
            ∫ w in (a i)..(b i), 1 / Real.log w) := (Finset.sum_sub_distrib _ _).symm
  rw [hsum]
  calc |∑ i ∈ Finset.range n,
        (((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
          ∫ w in (a i)..(b i), 1 / Real.log w)|
      ≤ ∑ i ∈ Finset.range n,
          |((((Finset.Ioc ⌊a i⌋₊ ⌊b i⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
            ∫ w in (a i)..(b i), 1 / Real.log w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, |CF| * T * L ^ (-A) := Finset.sum_le_sum h1
    _ = |CF| * (n : ℝ) * T * L ^ (-A) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring


/-! ### Toolkit for `s219f_change_of_variables`

The change of variables `(m, a, b, c) ↦ (m^a, m^b, m^c, m^(1-a-b-c))` is not available here as a
four-dimensional Jacobian. Instead the four logarithmic coordinates `sᵢ = log uᵢ` are introduced
one at a time, through the one-dimensional substitution `u = exp s`; `Real.exp` is monotone, so
the substitution needs no regularity of the integrand. -/

/-- The substitution `u = exp s` on a positive interval, for an arbitrary integrand. -/
private lemma s219f_int_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (G : ℝ → ℝ) :
    (∫ u in a..b, G u) = ∫ s in Real.log a..Real.log b, Real.exp s * G (Real.exp s) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := Real.log a) (b := Real.log b) (f := Real.exp) (f' := Real.exp) (g := G)
    Real.continuous_exp.continuousOn
    (fun y _ => Real.hasDerivAt_exp y)
    (fun y _ => (Real.exp_pos y).le)
  rw [Real.exp_log ha, Real.exp_log hb] at h
  rw [← h]
  exact intervalIntegral.integral_congr (fun y _ => by simp [Function.comp, mul_comm])

/-- Four nested logarithmic substitutions on a box. -/
private lemma s219f_four_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (F : ℝ → ℝ → ℝ → ℝ → ℝ) :
    (∫ u1 in a..b, ∫ u2 in a..b, ∫ u3 in a..b, ∫ v in a..b, F u1 u2 u3 v)
      = ∫ s1 in Real.log a..Real.log b, Real.exp s1 *
          ∫ s2 in Real.log a..Real.log b, Real.exp s2 *
            ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
              ∫ s4 in Real.log a..Real.log b, Real.exp s4 *
                F (Real.exp s1) (Real.exp s2) (Real.exp s3) (Real.exp s4) := by
  have h1 : ∀ u1 u2 u3 : ℝ, (∫ v in a..b, F u1 u2 u3 v)
      = ∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 u3 (Real.exp s4) :=
    fun u1 u2 u3 => s219f_int_exp ha hab (fun v => F u1 u2 u3 v)
  have h2 : ∀ u1 u2 : ℝ,
      (∫ u3 in a..b, ∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 u3 (Real.exp s4))
        = ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
            (∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 (Real.exp s3) (Real.exp s4)) :=
    fun u1 u2 => s219f_int_exp ha hab
      (fun u3 => ∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 u3 (Real.exp s4))
  have h3 : ∀ u1 : ℝ,
      (∫ u2 in a..b, ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
          (∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 (Real.exp s3) (Real.exp s4)))
        = ∫ s2 in Real.log a..Real.log b, Real.exp s2 *
            (∫ s3 in Real.log a..Real.log b, Real.exp s3 *
              (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
                F u1 (Real.exp s2) (Real.exp s3) (Real.exp s4))) :=
    fun u1 => s219f_int_exp ha hab
      (fun u2 => ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
        (∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 (Real.exp s3) (Real.exp s4)))
  have h4 :
      (∫ u1 in a..b, ∫ s2 in Real.log a..Real.log b, Real.exp s2 *
          (∫ s3 in Real.log a..Real.log b, Real.exp s3 *
            (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
              F u1 (Real.exp s2) (Real.exp s3) (Real.exp s4))))
        = ∫ s1 in Real.log a..Real.log b, Real.exp s1 *
            (∫ s2 in Real.log a..Real.log b, Real.exp s2 *
              (∫ s3 in Real.log a..Real.log b, Real.exp s3 *
                (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
                  F (Real.exp s1) (Real.exp s2) (Real.exp s3) (Real.exp s4)))) :=
    s219f_int_exp ha hab
      (fun u1 => ∫ s2 in Real.log a..Real.log b, Real.exp s2 *
        (∫ s3 in Real.log a..Real.log b, Real.exp s3 *
          (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
            F u1 (Real.exp s2) (Real.exp s3) (Real.exp s4))))
  rw [show (∫ u1 in a..b, ∫ u2 in a..b, ∫ u3 in a..b, ∫ v in a..b, F u1 u2 u3 v)
      = ∫ u1 in a..b, ∫ u2 in a..b, ∫ u3 in a..b,
          ∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 u3 (Real.exp s4) from by
    apply intervalIntegral.integral_congr
    intro u1 _
    apply intervalIntegral.integral_congr
    intro u2 _
    apply intervalIntegral.integral_congr
    intro u3 _
    exact h1 u1 u2 u3]
  rw [show (∫ u1 in a..b, ∫ u2 in a..b, ∫ u3 in a..b,
        ∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 u3 (Real.exp s4))
      = ∫ u1 in a..b, ∫ u2 in a..b, ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
          (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
            F u1 u2 (Real.exp s3) (Real.exp s4)) from by
    apply intervalIntegral.integral_congr
    intro u1 _
    apply intervalIntegral.integral_congr
    intro u2 _
    exact h2 u1 u2]
  rw [show (∫ u1 in a..b, ∫ u2 in a..b, ∫ s3 in Real.log a..Real.log b, Real.exp s3 *
        (∫ s4 in Real.log a..Real.log b, Real.exp s4 * F u1 u2 (Real.exp s3) (Real.exp s4)))
      = ∫ u1 in a..b, ∫ s2 in Real.log a..Real.log b, Real.exp s2 *
          (∫ s3 in Real.log a..Real.log b, Real.exp s3 *
            (∫ s4 in Real.log a..Real.log b, Real.exp s4 *
              F u1 (Real.exp s2) (Real.exp s3) (Real.exp s4))) from by
    apply intervalIntegral.integral_congr
    intro u1 _
    exact h3 u1]
  exact h4

/-- The left side of the change of variables in the four logarithmic coordinates
`sᵢ = log uᵢ`. -/
private lemma s219f_lhs_log_form {ε x t : ℝ} (ht : 2 ≤ t) :
    (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
        (fun (ε x t u1 u2 u3 : ℝ) => ∫ v in (2 : ℝ)..t, if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v then 1 / Real.log v else 0) ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3))
      = ∫ s1 in Real.log 2..Real.log t, Real.exp s1 *
          ∫ s2 in Real.log 2..Real.log t, Real.exp s2 *
            ∫ s3 in Real.log 2..Real.log t, Real.exp s3 *
              ∫ s4 in Real.log 2..Real.log t, Real.exp s4 *
                ((if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (Real.exp s1) (Real.exp s2) (Real.exp s3) (Real.exp s4)
                    then 1 / s4 else 0) / (s1 * s2 * s3)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hkey : ∀ u1 u2 u3 : ℝ,
      (fun (ε x t u1 u2 u3 : ℝ) => ∫ v in (2 : ℝ)..t, if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v then 1 / Real.log v else 0) ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)
        = ∫ v in (2 : ℝ)..t, (if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v then 1 / Real.log v else 0)
            / (Real.log u1 * Real.log u2 * Real.log u3) := by
    intro u1 u2 u3
    simp only [div_eq_mul_inv]
    rw [← intervalIntegral.integral_mul_const]
  simp only [hkey]
  rw [s219f_four_exp h2 ht (fun u1 u2 u3 v =>
    (if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v then 1 / Real.log v else 0)
      / (Real.log u1 * Real.log u2 * Real.log u3))]
  simp only [Real.log_exp]

/-! ### The certified grid and the region -/

/-- The left end of the certified grid is at most `upperC1 ε`. -/
private lemma s219f_grid_le_c1 {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperGridReal 0 ≤ upperC1 ε := by
  have h : (49996 : ℝ) / 400000 ≤ (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - 1 / 10 ^ 8 := by
    norm_num
  simp only [upperGridReal, upperGridPoint, upperC1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    mul_zero, add_zero]
  linarith

/-- `upperC4 ε` is at most the right end of the certified grid. -/
private lemma s219f_c4_le_grid {ε : ℝ} (hε : 0 ≤ ε) :
    upperC4 ε ≤ upperGridReal 64 := by
  have h : (1 : ℝ) / 4 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 8 - 0
      ≤ (49996 + 879 * 64 : ℝ) / 400000 := by
    norm_num
  simp only [upperGridReal, upperGridPoint, upperC4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- The right end of the certified grid is below `1/3`, so the fourth exponent is positive on
the grid box. -/
private lemma s219f_grid_lt_third : upperGridReal 64 < 1 / 3 := by
  have h : (49996 + 879 * 64 : ℝ) / 400000 < 1 / 3 := by norm_num
  simpa only [upperGridReal, upperGridPoint, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h

/-- The left end of the certified grid is positive. -/
private lemma s219f_grid_pos : 0 < upperGridReal 0 := by
  have h : (0 : ℝ) < (49996 : ℝ) / 400000 := by norm_num
  simpa only [upperGridReal, upperGridPoint, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    mul_zero, add_zero] using h

/-- On the grid box the fourth exponent `1 - a - b - c` is positive. -/
private lemma s219f_box_four_pos {a b c : ℝ} (ha : a ≤ upperGridReal 64)
    (hb : b ≤ upperGridReal 64) (hc : c ≤ upperGridReal 64) : 0 < 1 - a - b - c := by
  have h := s219f_grid_lt_third
  linarith

/-- Inside the deleted region the weight of the right side is the plain `1 / (a b c (1-a-b-c))`:
the inner test `(1-a-b-c)/c < 1` fails exactly on `c ≤ 1-a-b-c`. -/
private lemma s219f_region_weight {ε a b c : ℝ} (h1 : upperC1 ε ≤ c) (h2 : c ≤ b) (h3 : b ≤ a)
    (h4 : a ≤ upperC4 ε) (h5 : ¬ upperPrimeCovered ε a b c) (h6 : c ≤ 1 - a - b - c)
    (hc : 0 < c) :
    (if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε a b c then
        if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
      else 0) = 1 / (a * b * c * (1 - a - b - c)) := by
  have hlt : ¬ ((1 - a - b - c) / c < 1) := by
    rw [div_lt_one hc]
    linarith
  rw [if_pos ⟨h1, h2, h3, h4, h5⟩, if_neg hlt]

/-- Every admissible quadruple already lies in the box `(2, t]` on which the left side of
`s219f_change_of_variables` integrates, once `Y ≥ 2` and `Y ^ upperC1 ε ≥ 3`. This is what allows
the outer limits `2` and `t` of the four integrals to be relaxed to any interval containing the
admissible range. -/
private lemma s219f_adm_box_mem {ε x t u1 u2 u3 v : ℝ}
    (hY2 : 2 ≤ x ^ (11 / 20 + ε)) (hY3 : 3 ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε)
    (hc1pos : 0 < upperC1 ε) (hc4le1 : upperC4 ε ≤ 1)
    (hadm : (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v) :
    u1 ∈ Set.Ioc (2 : ℝ) t ∧ u2 ∈ Set.Ioc (2 : ℝ) t ∧ u3 ∈ Set.Ioc (2 : ℝ) t ∧
      v ∈ Set.Ioc (2 : ℝ) t := by
  try dsimp only at hadm
  obtain ⟨hmY, hmt, hc1, hu3u2, hu2u1, hu1c4, -, hu3v⟩ := hadm
  have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := by linarith
  have hm3 : (3 : ℝ) ≤ (u1 * u2 * u3 * v) ^ upperC1 ε :=
    le_trans hY3 (Real.rpow_le_rpow hY0 hmY.le hc1pos.le)
  have hm1 : (1 : ℝ) < u1 * u2 * u3 * v := by linarith
  have hu3 : 2 < u3 := by linarith
  have hu2 : 2 < u2 := by linarith
  have hu1 : 2 < u1 := by linarith
  have hv : 2 < v := by linarith
  have hu1t : u1 ≤ t := by
    have hle : (u1 * u2 * u3 * v) ^ upperC4 ε ≤ (u1 * u2 * u3 * v) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1.le hc4le1
    rw [Real.rpow_one] at hle
    linarith
  have h12 : (4 : ℝ) < u1 * u2 := by nlinarith [hu1, hu2]
  have h123 : (8 : ℝ) < u1 * u2 * u3 := by nlinarith [h12, hu3]
  have hprod : (1 : ℝ) ≤ u1 * u2 * u3 := by linarith
  have hv0 : (0 : ℝ) < v := by linarith
  have hvle : v ≤ u1 * u2 * u3 * v := by
    have h := mul_le_mul_of_nonneg_right hprod hv0.le
    simpa using h
  exact ⟨⟨hu1, hu1t⟩, ⟨hu2, by linarith⟩, ⟨hu3, by linarith⟩, ⟨hv, by linarith⟩⟩

/-- The deleted region lies inside the certified grid box. -/
private lemma s219f_region_in_grid {ε a b c : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (h1 : upperC1 ε ≤ c) (h2 : c ≤ b) (h3 : b ≤ a) (h4 : a ≤ upperC4 ε) :
    a ∈ Set.Icc (upperGridReal 0) (upperGridReal 64) ∧
      b ∈ Set.Icc (upperGridReal 0) (upperGridReal 64) ∧
      c ∈ Set.Icc (upperGridReal 0) (upperGridReal 64) := by
  have hc1 := s219f_grid_le_c1 hε8
  have hc4 := s219f_c4_le_grid hε
  have hpos := s219f_grid_pos.le
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The four logarithmic weights of the change of variables, multiplied out: after the
substitutions `uᵢ = m^{aᵢ}` the weight `exp s1 * (exp s2 * (exp s3 * (exp s4 * A/(s1 s2 s3))))`
is `exp (s1+s2+s3+s4) / (s1 s2 s3 s4)` times `A * s4`. -/
private lemma s219f_weight_eq {s1 s2 s3 s4 : ℝ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (h3 : s3 ≠ 0)
    (h4 : s4 ≠ 0) (A : ℝ) :
    Real.exp s1 * (Real.exp s2 * (Real.exp s3 * (Real.exp s4 * (A / (s1 * s2 * s3)))))
      = 1 / (s1 * s2 * s3 * s4) * (A * s4) * Real.exp (s1 + s2 + s3 + s4) := by
  have hs : s1 * s2 * s3 * s4 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  rw [Real.exp_add, Real.exp_add, Real.exp_add]
  field_simp



/-- LEAF: the innermost step, P0069 page 53, the prime number theorem for p4 with p1, p2, p3
fixed. HARD, for a PNT lane: the conditions of s219fAdm in v are monotone or, for the twelve
groupings, piecewise linear in 1 / log m, so the admissible v form at most K intervals, K
absolute, inside (p3, t / (p1 p2 p3)]; each is counted by `hpnt`, with log v ≥ c1 log Y. When
the admissible set is not empty, t / (p1 p2 p3) > Y^c1, so the O(K) endpoint errors and the two
excluded values p1, p2 are absorbed. The error is relative to t / (p1 p2 p3), a summable form.
Non-vacuity: p1 = 5, p2 = 3, p3 = 2 is admissible for the hypotheses; both sides vanish there
for large x. -/
theorem s219f_inner_prime_count
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ∀ p1 p2 p3 : ℕ, p1.Prime → p2.Prime → p3.Prime →
          |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
              s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ) -
            s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)| ≤
          C * (t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) * Real.log x ^ (-A) := by
  exact s219f_inner_prime_count_F9758 hpnt hε hε8

/-- PROVED: the accumulation of the inner errors, implicit on P0069 page 53. The weights
t / (p1 p2 p3) over all triples of primes up to t sum to t times the cube of the sum of 1 / p,
which is at most the harmonic sum, at most 1 + log t by Mathlib's `harmonic_le_one_add_log`;
with t ≤ 2 Y and log x ≥ 43 this is at most (3/5) log x, and 2 (3/5)^3 < 1. -/
theorem s219f_triple_weight_sum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) ≤
        x ^ (11 / 20 + ε) * Real.log x ^ (3 : ℝ) := by
  refine ⟨Real.exp 43, fun x hx t ht1 ht2 => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
  have hL : 43 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 43) hx
    rwa [Real.log_exp] at this
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
  have ht0 : 1 ≤ t := le_trans hY1 ht1
  have hn1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht0)
  have s3 : ∀ a b : ℕ, ∑ c ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
      t / ((a : ℝ) * (b : ℝ) * (c : ℝ)) = t / ((a : ℝ) * (b : ℝ)) *
        ∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), 1 / (p : ℝ) := by
    intro a b
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  have s2 : ∀ a : ℕ, ∑ b ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
      t / ((a : ℝ) * (b : ℝ)) = t / (a : ℝ) *
        ∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), 1 / (p : ℝ) := by
    intro a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  have s1 : ∑ a ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), t / (a : ℝ) = t *
        ∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), 1 / (p : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  simp_rw [s3, ← Finset.sum_mul, s2, ← Finset.sum_mul, s1]
  have hH0 : 0 ≤ ∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), 1 / (p : ℝ) :=
    Finset.sum_nonneg (fun p _ => by positivity)
  have hH1 : ∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), 1 / (p : ℝ) ≤
      ∑ k ∈ Finset.range (⌊t⌋₊ + 1), 1 / (k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => by positivity)
  have hh : ∑ k ∈ Finset.range (⌊t⌋₊ + 1), 1 / (k : ℝ) = ((harmonic ⌊t⌋₊ : ℚ) : ℝ) := by
    rw [Finset.sum_range_succ']
    simp [harmonic]
  have hlog := harmonic_le_one_add_log ⌊t⌋₊
  have hlt : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast hn1) (Nat.floor_le (by linarith))
  have hlt2 : Real.log t ≤ Real.log 2 + (11 / 20 + ε) * Real.log x := by
    have := Real.log_le_log (by linarith) ht2
    rwa [Real.log_mul (by norm_num) hY0.ne', Real.log_rpow hx0] at this
  have hH : ∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), 1 / (p : ℝ) ≤
      3 / 5 * Real.log x := by
    have := Real.log_two_lt_d9
    nlinarith
  have hl0 : 0 ≤ 3 / 5 * Real.log x := by linarith
  have hHH := mul_le_mul hH hH hH0 hl0
  have hHHH := mul_le_mul hHH hH hH0 (mul_nonneg hl0 hl0)
  have hfin := mul_le_mul ht2 hHHH (mul_nonneg (mul_nonneg hH0 hH0) hH0) (by linarith)
  have hp : Real.log x ^ (3 : ℝ) = Real.log x ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [hp]
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ 3 := by positivity
  calc _ = t * ((∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), 1 / (p : ℝ)) *
        (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), 1 / (p : ℝ)) *
        (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), 1 / (p : ℝ))) := by ring
    _ ≤ _ := hfin
    _ = 54 / 125 * (x ^ (11 / 20 + ε) * Real.log x ^ 3) := by ring
    _ ≤ _ := by linarith

section

open Filter MeasureTheory
open scoped ENNReal

/-! Coordinate slices of the deleted region. Each comparison becomes affine in the
logarithm of the moving prime after clearing the positive common denominator. -/

private def s219f_eval (q : ℝ × ℝ) (z : ℝ) : ℝ :=
  q.1 * z + q.2

@[simp]
private theorem s219f_eval_add (a b : ℝ × ℝ) (z : ℝ) :
    s219f_eval (a + b) z = s219f_eval a z + s219f_eval b z := by
  simp [s219f_eval, Prod.fst_add, Prod.snd_add]
  ring

@[simp]
private theorem s219f_eval_sub (a b : ℝ × ℝ) (z : ℝ) :
    s219f_eval (a - b) z = s219f_eval a z - s219f_eval b z := by
  simp [s219f_eval, Prod.fst_sub, Prod.snd_sub]
  ring

@[simp]
private theorem s219f_eval_smul (c : ℝ) (a : ℝ × ℝ) (z : ℝ) :
    s219f_eval (c • a) z = c * s219f_eval a z := by
  simp [s219f_eval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private noncomputable def s219f_root (q : ℝ × ℝ) : ℝ :=
  Real.exp (-q.2 / q.1)

private theorem s219f_eval_compare (q : ℝ × ℝ) {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (h : (s219f_root q ≤ v ↔ s219f_root q ≤ w) ∧ (v ≤ s219f_root q ↔ w ≤ s219f_root q)) :
    (s219f_eval q (Real.log v) ≤ 0 ↔ s219f_eval q (Real.log w) ≤ 0) ∧
      (s219f_eval q (Real.log v) < 0 ↔ s219f_eval q (Real.log w) < 0) := by
  have root_pos : 0 < s219f_root q := Real.exp_pos _
  have log_root : Real.log (s219f_root q) = -q.2 / q.1 := Real.log_exp _
  have hlog₁ : (Real.log (s219f_root q) ≤ Real.log v ↔
      Real.log (s219f_root q) ≤ Real.log w) := by
    simpa only [Real.log_le_log_iff root_pos hv, Real.log_le_log_iff root_pos hw] using h.1
  have hlog₂ : (Real.log v ≤ Real.log (s219f_root q) ↔
      Real.log w ≤ Real.log (s219f_root q)) := by
    simpa only [Real.log_le_log_iff hv root_pos, Real.log_le_log_iff hw root_pos] using h.2
  rw [log_root] at hlog₁ hlog₂
  rcases lt_trichotomy q.1 0 with hneg | hzero | hpos
  · have hle (u : ℝ) : s219f_eval q u ≤ 0 ↔ -q.2 / q.1 ≤ u := by
      rw [div_le_iff_of_neg hneg]
      unfold s219f_eval
      constructor <;> intro hh <;> linarith
    have hlt (u : ℝ) : s219f_eval q u < 0 ↔ -q.2 / q.1 < u := by
      rw [div_lt_iff_of_neg hneg]
      unfold s219f_eval
      constructor <;> intro hh <;> linarith
    simp only [hle, hlt]
    exact ⟨hlog₁, by simpa only [not_le] using not_congr hlog₂⟩
  · simp [s219f_eval, hzero]
  · have hle (u : ℝ) : s219f_eval q u ≤ 0 ↔ u ≤ -q.2 / q.1 := by
      rw [le_div_iff₀ hpos]
      unfold s219f_eval
      constructor <;> intro hh <;> linarith
    have hlt (u : ℝ) : s219f_eval q u < 0 ↔ u < -q.2 / q.1 := by
      rw [lt_div_iff₀ hpos]
      unfold s219f_eval
      constructor <;> intro hh <;> linarith
    simp only [hle, hlt]
    exact ⟨hlog₂, by simpa only [not_le] using not_congr hlog₁⟩

private noncomputable def s219f_pair_forms (ε : ℝ) (L m n : ℝ × ℝ) : List (ℝ × ℝ) :=
  let c := 2 * (1 / 16 - 1 / 10 ^ 5) - ε
  let k := (36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε
  [n - m, m - (1 / 2 : ℝ) • L, ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) • L - n,
    n - k • L, (2 : ℝ) • n - m - c • L, m - k • L,
    (4 : ℝ) • m + (3 : ℝ) • n - (2 + c) • L, (2 - c) • L - ((4 : ℝ) • m + (3 : ℝ) • n),
    (4 : ℝ) • m + n - (2 + c) • L, (2 - c) • L - ((4 : ℝ) • m + n)]

private theorem s219f_pair_region_eval (ε z : ℝ) (L m n : ℝ × ℝ)
    (hL : 0 < s219f_eval L z) :
    upperPairRegion ε (s219f_eval m z / s219f_eval L z) (s219f_eval n z / s219f_eval L z) ↔
      s219f_eval (n - m) z ≤ 0 ∧
      s219f_eval (m - (1 / 2 : ℝ) • L) z ≤ 0 ∧
      s219f_eval (((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε) • L - n) z ≤ 0 ∧
      s219f_eval (n - ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) • L) z ≤ 0 ∧
      ((s219f_eval ((2 : ℝ) • n - m - (2 * (1 / 16 - 1 / 10 ^ 5) - ε) • L) z ≤ 0 ∧
        s219f_eval (m - ((36 * (2 * (1 / 16 - 1 / 10 ^ 5)) - 2) / 11 - ε) • L) z ≤ 0) ∨
       (s219f_eval ((4 : ℝ) • m + (3 : ℝ) • n - (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L) z ≤ 0 ∧
        s219f_eval ((2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L - ((4 : ℝ) • m + (3 : ℝ) • n)) z ≤ 0) ∨
       (s219f_eval ((4 : ℝ) • m + n - (2 + (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L) z ≤ 0 ∧
        s219f_eval ((2 - (2 * (1 / 16 - 1 / 10 ^ 5) - ε)) • L - ((4 : ℝ) • m + n)) z ≤ 0)) := by
  set d := s219f_eval L z
  set u := s219f_eval m z
  set v := s219f_eval n z
  set c : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5) - ε
  have hfirst : 2 * (v / d) - 2 * (1 / 16 - 1 / 10 ^ 5) + ε = (2 * v - c * d) / d := by
    dsimp only [c]
    field_simp
    <;> ring
  have hsecond : 4 * (u / d) + 3 * (v / d) - 2 = (4 * u + 3 * v - 2 * d) / d := by
    field_simp
    <;> ring
  have hthird : 4 * (u / d) + v / d - 2 = (4 * u + v - 2 * d) / d := by
    field_simp
    <;> ring
  unfold upperPairRegion
  rw [hfirst, hsecond, hthird]
  simp only [s219f_eval_add, s219f_eval_sub, s219f_eval_smul, sub_nonpos, abs_le,
    div_le_div_iff_of_pos_right hL, div_le_iff₀ hL, le_div_iff₀ hL]
  have e1 : 2 * v - c * d ≤ u ↔ 2 * v - u ≤ c * d := by
    constructor <;> intro hh <;> linarith
  have e2 (b : ℝ) : b - 2 * d ≤ c * d ↔ b ≤ (2 + c) * d := by
    rw [add_mul]
    constructor <;> intro hh <;> linarith
  have e3 (b : ℝ) : -c * d ≤ b - 2 * d ↔ (2 - c) * d ≤ b := by
    rw [sub_mul, neg_mul]
    constructor <;> intro hh <;> linarith
  rw [e1, e2, e2, e3, e3]
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (or_congr Iff.rfl (or_congr and_comm and_comm)))))

private theorem s219f_pair_region_sat (ε : ℝ) (L m n : ℝ × ℝ) {v w : ℝ}
    (hv : 0 < s219f_eval L v) (hw : 0 < s219f_eval L w)
    (h : ∀ q ∈ s219f_pair_forms ε L m n, s219f_eval q v ≤ 0 ↔ s219f_eval q w ≤ 0) :
    upperPairRegion ε (s219f_eval m v / s219f_eval L v) (s219f_eval n v / s219f_eval L v) ↔
    upperPairRegion ε (s219f_eval m w / s219f_eval L w) (s219f_eval n w / s219f_eval L w) := by
  rw [s219f_pair_region_eval ε v L m n hv, s219f_pair_region_eval ε w L m n hw]
  simp only [s219f_pair_forms, List.mem_cons, List.not_mem_nil, or_false] at h
  apply and_congr (h _ (by simp))
  apply and_congr (h _ (by simp))
  apply and_congr (h _ (by simp))
  apply and_congr (h _ (by simp))
  exact or_congr (and_congr (h _ (by simp)) (h _ (by simp)))
    (or_congr (and_congr (h _ (by simp)) (h _ (by simp)))
      (and_congr (h _ (by simp)) (h _ (by simp))))

private noncomputable def s219f_covered_forms (ε : ℝ) (L a b c : ℝ × ℝ) : List (ℝ × ℝ) :=
  [(a, b), (b, a), (a, c), (c, a), (b, c), (c, b), (a + b, c), (c, a + b),
    (a + c, b), (b, a + c), (b + c, a), (a, b + c)].flatMap fun q => s219f_pair_forms ε L q.1 q.2

private theorem s219f_covered_region_sat (ε : ℝ) (L a b c : ℝ × ℝ) {v w : ℝ}
    (hv : 0 < s219f_eval L v) (hw : 0 < s219f_eval L w)
    (h : ∀ q ∈ s219f_covered_forms ε L a b c, s219f_eval q v ≤ 0 ↔ s219f_eval q w ≤ 0) :
    upperPrimeCovered ε (s219f_eval a v / s219f_eval L v)
      (s219f_eval b v / s219f_eval L v) (s219f_eval c v / s219f_eval L v) ↔
    upperPrimeCovered ε (s219f_eval a w / s219f_eval L w)
      (s219f_eval b w / s219f_eval L w) (s219f_eval c w / s219f_eval L w) := by
  have pair (m n : ℝ × ℝ)
      (hmn : (m,n) ∈ [(a, b), (b, a), (a, c), (c, a), (b, c), (c, b), (a + b, c), (c, a + b),
        (a + c, b), (b, a + c), (b + c, a), (a, b + c)]) :=
    s219f_pair_region_sat ε L m n hv hw fun q hq => h q
      (List.mem_flatMap.mpr ⟨(m,n), hmn, hq⟩)
  unfold upperPrimeCovered
  simp only [← add_div, ← s219f_eval_add]
  rw [pair a b (by simp), pair b a (by simp), pair a c (by simp), pair c a (by simp),
    pair b c (by simp), pair c b (by simp), pair (a + b) c (by simp), pair c (a + b) (by simp),
    pair (a + c) b (by simp), pair b (a + c) (by simp), pair (b + c) a (by simp),
    pair a (b + c) (by simp)]


private noncomputable def s219f_slice_forms (ε x t : ℝ) (a b c d : ℝ × ℝ) :
    List (ℝ × ℝ) :=
  let L := a + b + c + d
  [(0, Real.log (x ^ (11 / 20 + ε))) - L, L - (0, Real.log t),
    upperC1 ε • L - c, c - b, b - a, a - upperC4 ε • L, c - d] ++
    s219f_covered_forms ε L a b c

private theorem s219f_adm_log {ε x t a b c d : ℝ}
    (hx : 0 < x) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    s219fAdm ε x t a b c d ↔
      Real.log (x ^ (11 / 20 + ε)) < Real.log (a * b * c * d) ∧
      Real.log (a * b * c * d) ≤ Real.log t ∧
      upperC1 ε * Real.log (a * b * c * d) ≤ Real.log c ∧
      Real.log c < Real.log b ∧ Real.log b < Real.log a ∧
      Real.log a < upperC4 ε * Real.log (a * b * c * d) ∧
      ¬ upperPrimeCovered ε (Real.log a / Real.log (a * b * c * d))
        (Real.log b / Real.log (a * b * c * d)) (Real.log c / Real.log (a * b * c * d)) ∧
      Real.log c < Real.log d := by
  have hprod : 0 < a * b * c * d := by positivity
  have hy : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx _
  have hc1 : 0 < (a * b * c * d) ^ upperC1 ε := Real.rpow_pos_of_pos hprod _
  have hc4 : 0 < (a * b * c * d) ^ upperC4 ε := Real.rpow_pos_of_pos hprod _
  unfold s219fAdm
  simp only [← Real.log_rpow hprod, Real.log_lt_log_iff hy hprod, Real.log_le_log_iff hprod ht,
    Real.log_le_log_iff hc1 hc, Real.log_lt_log_iff hc hb, Real.log_lt_log_iff hb ha,
    Real.log_lt_log_iff ha hc4, Real.log_lt_log_iff hc hd]

private theorem s219f_adm_log_sat (ε x t : ℝ) (a b c d : ℝ × ℝ) {v w : ℝ}
    (hv : 0 < s219f_eval (a + b + c + d) v)
    (hw : 0 < s219f_eval (a + b + c + d) w)
    (h : ∀ q ∈ s219f_slice_forms ε x t a b c d,
      (s219f_eval q v ≤ 0 ↔ s219f_eval q w ≤ 0) ∧
      (s219f_eval q v < 0 ↔ s219f_eval q w < 0)) :
    let L := a + b + c + d
    (Real.log (x ^ (11 / 20 + ε)) < s219f_eval L v ∧ s219f_eval L v ≤ Real.log t ∧
      upperC1 ε * s219f_eval L v ≤ s219f_eval c v ∧
      s219f_eval c v < s219f_eval b v ∧ s219f_eval b v < s219f_eval a v ∧
      s219f_eval a v < upperC4 ε * s219f_eval L v ∧
      ¬ upperPrimeCovered ε (s219f_eval a v / s219f_eval L v)
        (s219f_eval b v / s219f_eval L v) (s219f_eval c v / s219f_eval L v) ∧
      s219f_eval c v < s219f_eval d v) ↔
    (Real.log (x ^ (11 / 20 + ε)) < s219f_eval L w ∧ s219f_eval L w ≤ Real.log t ∧
      upperC1 ε * s219f_eval L w ≤ s219f_eval c w ∧
      s219f_eval c w < s219f_eval b w ∧ s219f_eval b w < s219f_eval a w ∧
      s219f_eval a w < upperC4 ε * s219f_eval L w ∧
      ¬ upperPrimeCovered ε (s219f_eval a w / s219f_eval L w)
        (s219f_eval b w / s219f_eval L w) (s219f_eval c w / s219f_eval L w) ∧
      s219f_eval c w < s219f_eval d w) := by
  set L := a + b + c + d
  have hY := (h ((0, Real.log (x ^ (11 / 20 + ε))) - L) (by simp [s219f_slice_forms, L])).2
  have ht := (h (L - (0, Real.log t)) (by simp [s219f_slice_forms, L])).1
  have hc₁ := (h (upperC1 ε • L - c) (by simp [s219f_slice_forms, L])).1
  have hcb := (h (c - b) (by simp [s219f_slice_forms])).2
  have hba := (h (b - a) (by simp [s219f_slice_forms])).2
  have ha₄ := (h (a - upperC4 ε • L) (by simp [s219f_slice_forms, L])).2
  have hcd := (h (c - d) (by simp [s219f_slice_forms])).2
  have hcov := s219f_covered_region_sat ε L a b c hv hw fun q hq =>
    (h q (List.mem_append_right _ hq)).1
  simp only [s219f_eval_sub, s219f_eval_smul, sub_nonpos, sub_neg] at hY ht hc₁ hcb hba ha₄ hcd
  have heval (k u : ℝ) : s219f_eval (0, k) u = k := by simp [s219f_eval]
  simp only [heval] at hY ht
  exact and_congr hY (and_congr ht (and_congr hc₁ (and_congr hcb
    (and_congr hba (and_congr ha₄ (and_congr (not_congr hcov) hcd))))))

private theorem s219f_update_product (k : Fin 4 → ℝ) (i : Fin 4) (z : ℝ) :
    (Function.update k i z 0 * Function.update k i z 1 * Function.update k i z 2 *
      Function.update k i z 3) = (∏ j ∈ Finset.univ.erase i, k j) * z := by
  rw [← Fin.prod_univ_four, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 z k

private theorem s219f_slice_endpoints {ε x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (k : Fin 4 → ℝ) (i : Fin 4) (hk : ∀ j, j ≠ i → 2 ≤ k j) :
    ∃ R : Finset ℝ, R.card ≤ 129 ∧
      (2 : ℝ) ∈ R ∧ t / (∏ j ∈ Finset.univ.erase i, k j) ∈ R ∧
      ∀ v w : ℝ, 2 < v → 2 < w →
        (∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) →
        (s219fAdm ε x t (Function.update k i v 0) (Function.update k i v 1)
            (Function.update k i v 2) (Function.update k i v 3) ↔
          s219fAdm ε x t (Function.update k i w 0) (Function.update k i w 1)
            (Function.update k i w 2) (Function.update k i w 3)) := by
  classical
  let f : Fin 4 → ℝ × ℝ := fun j => if j = i then (1, 0) else (0, Real.log (k j))
  let L := f 0 + f 1 + f 2 + f 3
  let Q := s219f_slice_forms ε x t (f 0) (f 1) (f 2) (f 3)
  let B := t / (∏ j ∈ Finset.univ.erase i, k j)
  let R := (2 :: B :: Q.map s219f_root).toFinset
  have hR : R.card ≤ 129 := by
    refine le_trans (List.toFinset_card_le (2 :: B :: Q.map s219f_root)) ?_
    change 129 ≤ 129
    exact le_rfl
  refine ⟨R, hR, by simp [R], by simp [R, B], ?_⟩
  intro v w hv hw hcell
  have hq (q : ℝ × ℝ) (hq : q ∈ Q) : s219f_root q ∈ R := by
    simp only [R, List.mem_toFinset, List.mem_cons]
    exact Or.inr (Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩))
  have hk2 (z : ℝ) (hz : 2 < z) (j : Fin 4) : 2 ≤ Function.update k i z j := by
    by_cases hij : j = i
    · subst j
      simpa only [Function.update_self] using hz.le
    · simpa only [Function.update_of_ne hij] using hk j hij
  have hk0 (z : ℝ) (hz : 2 < z) (j : Fin 4) : 0 < Function.update k i z j :=
    lt_of_lt_of_le (by norm_num) (hk2 z hz j)
  have heval (z : ℝ) (j : Fin 4) :
      s219f_eval (f j) (Real.log z) = Real.log (Function.update k i z j) := by
    by_cases hj : j = i
    · subst j
      simp [f, s219f_eval]
    · simp [f, s219f_eval, hj]
  have hprod (z : ℝ) (hz : 2 < z) :
      1 < Function.update k i z 0 * Function.update k i z 1 *
          Function.update k i z 2 * Function.update k i z 3 := by
    have h₁ := mul_le_mul (hk2 z hz 0) (hk2 z hz 1) (by norm_num) (hk0 z hz 0).le
    have h₂ := mul_le_mul h₁ (hk2 z hz 2) (by norm_num)
      (mul_nonneg (hk0 z hz 0).le (hk0 z hz 1).le)
    have h₃ := mul_le_mul h₂ (hk2 z hz 3) (by norm_num)
      (mul_nonneg (mul_nonneg (hk0 z hz 0).le (hk0 z hz 1).le) (hk0 z hz 2).le)
    norm_num at h₃
    linarith
  have hevalL (z : ℝ) (hz : 2 < z) :
      s219f_eval L (Real.log z) =
        Real.log (Function.update k i z 0 * Function.update k i z 1 *
          Function.update k i z 2 * Function.update k i z 3) := by
    simp only [L, s219f_eval_add, heval]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero (hk0 z hz 0).ne' (hk0 z hz 1).ne')
      (hk0 z hz 2).ne') (hk0 z hz 3).ne',
      Real.log_mul (mul_ne_zero (hk0 z hz 0).ne' (hk0 z hz 1).ne') (hk0 z hz 2).ne',
      Real.log_mul (hk0 z hz 0).ne' (hk0 z hz 1).ne']
  have hL (z : ℝ) (hz : 2 < z) : 0 < s219f_eval L (Real.log z) := by
    rw [hevalL z hz]
    exact Real.log_pos (hprod z hz)
  have hs := s219f_adm_log_sat ε x t (f 0) (f 1) (f 2) (f 3) (hL v hv) (hL w hw)
    (fun q hQ => s219f_eval_compare q (by linarith) (by linarith) (hcell _ (hq q hQ)))
  rw [s219f_adm_log hx ht (hk0 v hv 0) (hk0 v hv 1) (hk0 v hv 2) (hk0 v hv 3),
    s219f_adm_log hx ht (hk0 w hw 0) (hk0 w hw 1) (hk0 w hw 2) (hk0 w hw 3)]
  dsimp only at hs
  simpa only [← hevalL v hv, ← hevalL w hw, ← heval] using hs

private theorem s219f_slice_support {ε x t : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx : 1 ≤ x) (hx3 : 3 ≤ x ^ (11 / 200 : ℝ)) (k : Fin 4 → ℝ) (i : Fin 4) {z : ℝ}
    (hM : 0 < ∏ j ∈ Finset.univ.erase i, k j)
    (hz : s219fAdm ε x t (Function.update k i z 0) (Function.update k i z 1)
      (Function.update k i z 2) (Function.update k i z 3)) :
    2 < z ∧ z ≤ t / (∏ j ∈ Finset.univ.erase i, k j) ∧
      x ^ (11 / 200 : ℝ) ≤ z ∧ (11 / 200) * Real.log x ≤ Real.log z := by
  rcases hz with ⟨hY, ht, hc1, hcb, hba, -, -, hcd⟩
  have hcut : (1 / 9 : ℝ) ≤ upperC1 ε := by
    unfold upperC1
    linarith
  have hpow : x ^ (11 / 200 : ℝ) ≤
      (Function.update k i z 0 * Function.update k i z 1 * Function.update k i z 2 *
        Function.update k i z 3) ^ upperC1 ε := by
    have hprod := mul_le_mul (show (11 / 20 : ℝ) ≤ 11 / 20 + ε by linarith) hcut
      (by norm_num) (by linarith : 0 ≤ 11 / 20 + ε)
    calc
      _ ≤ x ^ ((11 / 20 + ε) * upperC1 ε) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = (x ^ (11 / 20 + ε)) ^ upperC1 ε := Real.rpow_mul (by linarith) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hY.le (by linarith)
  have hcoords : ∀ j : Fin 4, x ^ (11 / 200 : ℝ) ≤ Function.update k i z j := by
    intro j
    have h₃ := hpow.trans hc1
    fin_cases j
    · exact (h₃.trans hcb.le).trans hba.le
    · exact h₃.trans hcb.le
    · exact h₃
    · exact h₃.trans hcd.le
  have hlow : x ^ (11 / 200 : ℝ) ≤ z := by simpa using hcoords i
  refine ⟨by linarith, ?_, hlow, ?_⟩
  · rw [s219f_update_product] at ht
    exact (le_div_iff₀ hM).mpr (by simpa [mul_comm] using ht)
  · have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hlow
    rwa [Real.log_rpow (by linarith)] at this

/-! The PNT discrepancy on the resulting intervals. The endpoints may occur in the
prime count and are included in the error bound. -/

private theorem s219f_cell_pnt
    {A x t B CP : ℝ} {R : Finset ℝ} {S : ℝ → Prop}
    (hA : 0 < A) (hx : 0 < Real.log x) (ht : 2 ≤ t) (hBt : B ≤ t) (hCP : 0 ≤ CP)
    (hpnt : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |(((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) - ∫ z in a..b, 1 / Real.log z| ≤
        CP * b * Real.log b ^ (-A))
    (h2R : (2 : ℝ) ∈ R) (hBR : B ∈ R) (hRcard : R.card ≤ 129)
    (hsupport : ∀ z, S z → 2 < z ∧ z ≤ B ∧ (11 / 200) * Real.log x ≤ Real.log z)
    (hE : (∃ z, S z) → 1 ≤ B * Real.log x ^ (-A)) (hB : 0 ≤ B)
    (hsat : ∀ v w : ℝ, 2 < v → 2 < w →
      (∀ ρ ∈ R, (ρ ≤ v ↔ ρ ≤ w) ∧ (v ≤ ρ ↔ w ≤ ρ)) → (S v ↔ S w)) :
    |((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p : ℕ => S (p : ℝ))).card : ℝ) -
       ∫ z in (2 : ℝ)..t, if S z then 1 / Real.log z else 0| ≤
      ((130 : ℝ) * (2 ^ (129 : ℕ) + 1) + 2 ^ (129 : ℕ) * CP * (11 / 200 : ℝ) ^ (-A)) *
        (B * Real.log x ^ (-A)) := by
  classical
  have hlogpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hx.le _
  rcases Classical.em (∃ z, S z) with hne | he
  · let G : Finset (Finset ℝ) := R.powerset.filter (fun σ =>
      ∃ v : ℝ, v ∉ R ∧ S v ∧ R.filter (fun ρ => ρ < v) = σ)
    let Aa : Finset ℝ → ℝ := fun σ => if h : σ.Nonempty then σ.max' h else 0
    let Bb : Finset ℝ → ℝ := fun σ => if h : (R \ σ).Nonempty then (R \ σ).min' h else 0
    have hAeqOf (σ : Finset ℝ) (h : σ.Nonempty) : Aa σ = σ.max' h := dite_eq_left h
    have hBeqOf (σ : Finset ℝ) (h : (R \ σ).Nonempty) : Bb σ = (R \ σ).min' h := dite_eq_left h
    have hCell : ∀ σ ∈ G, σ ⊆ R ∧ σ.Nonempty ∧ (R \ σ).Nonempty ∧
        (2 ≤ Aa σ ∧ Aa σ < Bb σ ∧ Bb σ ≤ t ∧ Bb σ ≤ B ∧
          (11 / 200) * Real.log x ≤ Real.log (Bb σ)) := by
      intro σ hσG
      obtain ⟨hpow, w, hwR, hwS, hwσ⟩ := Finset.mem_filter.mp hσG
      obtain ⟨hw2, hwtM, hwlog⟩ := hsupport w hwS
      have hσR : σ ⊆ R := Finset.mem_powerset.mp hpow
      have h2in : (2 : ℝ) ∈ R.filter (fun ρ => ρ < w) := Finset.mem_filter.mpr ⟨h2R, hw2⟩
      have htMsdiff : B ∈ R \ σ := by
        refine Finset.mem_sdiff.mpr ⟨hBR, ?_⟩
        rw [← hwσ]
        exact fun hc => absurd (Finset.mem_filter.mp hc).2 (not_lt.mpr hwtM)
      have h2inσ : (2 : ℝ) ∈ σ := hwσ ▸ h2in
      have hσne : σ.Nonempty := ⟨2, h2inσ⟩
      have hσne' : (R \ σ).Nonempty := ⟨B, htMsdiff⟩
      have hAeq : Aa σ = σ.max' hσne := hAeqOf σ hσne
      have hBeq : Bb σ = (R \ σ).min' hσne' := hBeqOf σ hσne'
      have hwcell : w ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') :=
        (s219f_cell_iff hσR hσne hσne').mp hwσ
      have h2A : 2 ≤ Aa σ := by
        rw [hAeq]
        exact σ.le_max' 2 h2inσ
      have hABlt : Aa σ < Bb σ := by
        rw [hAeq, hBeq]; exact lt_of_lt_of_le hwcell.1 hwcell.2
      have hBtM : Bb σ ≤ B := by
        rw [hBeq]
        exact (R \ σ).min'_le (B) htMsdiff
      have hBt : Bb σ ≤ t := le_trans hBtM hBt
      have hlogB : (11 / 200) * Real.log x ≤ Real.log (Bb σ) := by
        have h1 : w ≤ Bb σ := by rw [hBeq]; exact hwcell.2
        have h2 : Real.log w ≤ Real.log (Bb σ) := Real.log_le_log (by linarith) h1
        linarith
      exact ⟨hσR, hσne, hσne', h2A, hABlt, hBt, hBtM, hlogB⟩
    -- the cell of a point of `S`, and vice versa
    have hiff : ∀ v ∈ Set.Ioc (2 : ℝ) t, v ∉ (R : Set ℝ) →
        (S v ↔ ∃ σ ∈ G, v ∈ Set.Ioc (Aa σ) (Bb σ)) := by
      intro v hv hvR
      constructor
      · intro hS
        obtain ⟨hv2, hvtM, hvlog⟩ := hsupport v hS
        have hσR : R.filter (fun ρ => ρ < v) ⊆ R := Finset.filter_subset _ _
        have hσne : (R.filter (fun ρ => ρ < v)).Nonempty :=
          ⟨2, Finset.mem_filter.mpr ⟨h2R, hv2⟩⟩
        have hσne' : (R \ R.filter (fun ρ => ρ < v)).Nonempty := by
          refine ⟨B, Finset.mem_sdiff.mpr ⟨hBR, ?_⟩⟩
          exact fun hc => absurd (Finset.mem_filter.mp hc).2 (not_lt.mpr hvtM)
        have hcellmem : v ∈ Set.Ioc ((R.filter (fun ρ => ρ < v)).max' hσne)
            ((R \ R.filter (fun ρ => ρ < v)).min' hσne') :=
          (s219f_cell_iff hσR hσne hσne').mp rfl
        refine ⟨R.filter (fun ρ => ρ < v),
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hσR, v, hvR, hS, rfl⟩, ?_⟩
        have hAeq : Aa (R.filter (fun ρ => ρ < v)) = (R.filter (fun ρ => ρ < v)).max' hσne :=
          hAeqOf _ hσne
        have hBeq : Bb (R.filter (fun ρ => ρ < v)) =
            (R \ R.filter (fun ρ => ρ < v)).min' hσne' := hBeqOf _ hσne'
        rwa [hAeq, hBeq]
      · rintro ⟨σ, hσG, hvcell⟩
        obtain ⟨hσR, hσne, hσne', h2A, hABlt, hBt, hBtM', hlogB⟩ := hCell σ hσG
        obtain ⟨-, w, hwR, hwS, hwσ⟩ := Finset.mem_filter.mp hσG
        have hAeq : Aa σ = σ.max' hσne := hAeqOf σ hσne
        have hBeq : Bb σ = (R \ σ).min' hσne' := hBeqOf σ hσne'
        have hvcell' : v ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') := by
          rwa [hAeq, hBeq] at hvcell
        have hrel := s219f_cell_hcell hvR hwR
          ((s219f_cell_iff hσR hσne hσne').mpr hvcell') hwσ
        exact (hsat v w hv.1 (hsupport w hwS).1 hrel).mpr hwS
    -- uniqueness of the cell
    have huniq : ∀ σ ∈ G, ∀ τ ∈ G, ∀ v : ℝ,
        v ∈ Set.Ioc (Aa σ) (Bb σ) → v ∈ Set.Ioc (Aa τ) (Bb τ) → σ = τ := by
      intro σ hσG τ hτG v hvσ hvτ
      obtain ⟨hσR, hσne, hσne', -⟩ := hCell σ hσG
      obtain ⟨hτR, hτne, hτne', -⟩ := hCell τ hτG
      have hvσ' : v ∈ Set.Ioc (σ.max' hσne) ((R \ σ).min' hσne') := by
        rwa [hAeqOf σ hσne, hBeqOf σ hσne'] at hvσ
      have hvτ' : v ∈ Set.Ioc (τ.max' hτne) ((R \ τ).min' hτne') := by
        rwa [hAeqOf τ hτne, hBeqOf τ hτne'] at hvτ
      rw [← (s219f_cell_iff hσR hσne hσne').mpr hvσ',
        (s219f_cell_iff hτR hτne hτne').mpr hvτ']
    -- the two abstract lemmas
    have hcnt := s219f_cell_count (R := R) (G := G) (a := Aa) (b := Bb) (Sf := S) (t := t)
      (by linarith) (fun σ hσ => (hCell σ hσ).2.2.2.1)
      (fun σ hσ => (hCell σ hσ).2.2.2.2.1) (fun σ hσ => (hCell σ hσ).2.2.2.2.2.1)
      (fun v hv => (hsupport v hv).1) hiff huniq
    have hint := s219f_cell_integral (R := R) (G := G) (a := Aa) (b := Bb) (Sf := S) (t := t)
      ht (fun σ hσ => (hCell σ hσ).2.2.2.1)
      (fun σ hσ => (hCell σ hσ).2.2.2.2.1) (fun σ hσ => (hCell σ hσ).2.2.2.2.2.1) hiff huniq

    have hpowerset : G.card ≤ 2 ^ (129 : ℕ) := by
      calc G.card ≤ R.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ R.card := Finset.card_powerset _
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hRcard
    have hcardR : (R.card : ℝ) ≤ 129 := by exact_mod_cast hRcard
    have hcardG : (G.card : ℝ) ≤ 2 ^ (129 : ℕ) := by exact_mod_cast hpowerset
    have hcost : ((R.card + 1) * (G.card + 1) : ℝ) ≤
        (130 : ℝ) * (2 ^ (129 : ℕ) + 1) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    have hscaled : 0 ≤ (11 / 200 : ℝ) ^ (-A) := Real.rpow_nonneg (by norm_num) _
    have herr (σ : Finset ℝ) (hσ : σ ∈ G) :
        |(((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ) -
         ∫ z in (Aa σ)..(Bb σ), 1 / Real.log z| ≤
        CP * (11 / 200 : ℝ) ^ (-A) * (B * Real.log x ^ (-A)) := by
      obtain ⟨-, -, -, h2A, hABlt, -, hBb, hlogB⟩ := hCell σ hσ
      have hpos : 0 < Real.log (Bb σ) := Real.log_pos (by linarith)
      have hlog : Real.log (Bb σ) ^ (-A) ≤ (11 / 200 : ℝ) ^ (-A) * Real.log x ^ (-A) := by
        rw [← Real.mul_rpow (by norm_num) hx.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hx) hlogB (neg_nonpos.mpr hA.le)
      calc
        _ ≤ CP * Bb σ * Real.log (Bb σ) ^ (-A) := hpnt _ _ h2A hABlt.le
        _ ≤ CP * B * ((11 / 200 : ℝ) ^ (-A) * Real.log x ^ (-A)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBb hCP) hlog (Real.rpow_nonneg hpos.le _)
            (mul_nonneg hCP hB)
        _ = _ := by ring
    have hsum :
        |(∑ σ ∈ G, (((Finset.Ioc ⌊Aa σ⌋₊ ⌊Bb σ⌋₊).filter Nat.Prime).card : ℝ)) -
          ∑ σ ∈ G, ∫ z in (Aa σ)..(Bb σ), 1 / Real.log z| ≤
        (2 : ℝ) ^ (129 : ℕ) * (CP * (11 / 200 : ℝ) ^ (-A) * (B * Real.log x ^ (-A))) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum herr).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcardG (by positivity))
    rw [hint]
    refine (abs_sub_le _ _ _).trans (add_le_add hcnt hsum |>.trans ?_)
    calc
      _ ≤ (130 : ℝ) * (2 ^ (129 : ℕ) + 1) * (B * Real.log x ^ (-A)) +
          (2 : ℝ) ^ (129 : ℕ) * (CP * (11 / 200 : ℝ) ^ (-A) * (B * Real.log x ^ (-A))) :=
        add_le_add_left (hcost.trans (le_mul_of_one_le_right (by positivity) (hE hne))) _
      _ = _ := by ring
  · have hn (z : ℝ) : ¬ S z := fun hz => he ⟨z, hz⟩
    simp [hn]
    positivity

private noncomputable def s219f_primes (t : ℝ) : Finset ℕ :=
  (Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime

private noncomputable def s219f_prime_measure (t : ℝ) : Measure ℝ :=
  ∑ p ∈ s219f_primes t, Measure.dirac (p : ℝ)

private noncomputable def s219f_log_measure (t : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc 2 t)).withDensity fun y => ENNReal.ofReal (1 / Real.log y)

private theorem s219f_prime_measure_finite (t : ℝ) :
    IsFiniteMeasure (s219f_prime_measure t) := by
  unfold s219f_prime_measure
  constructor
  rw [Measure.finsetSum_apply _ _ Set.univ]
  simp

private theorem s219f_log_measure_finite (t : ℝ) :
    IsFiniteMeasure (s219f_log_measure t) := by
  constructor
  rw [s219f_log_measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnon : 0 ≤ (1 : ℝ) / Real.log 2 := one_div_nonneg.mpr (Real.log_nonneg (by norm_num))
  let C : NNReal := ⟨1 / Real.log 2, hnon⟩
  refine setLIntegral_lt_top_of_le_nnreal measure_Ioc_lt_top.ne ⟨C, ?_⟩
  intro u hu
  have heq : (C : ℝ≥0∞) = ENNReal.ofReal (1 / Real.log 2) :=
    (@ENNReal.ofReal_coe_nnreal C).symm
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (Real.log_pos (by norm_num))
    (Real.log_le_log (by norm_num) hu.1.le))

private theorem s219f_integral_prime_measure (t : ℝ) {f : ℝ → ℝ} :
    (∫ y, f y ∂s219f_prime_measure t) = ∑ p ∈ s219f_primes t, f (p : ℝ) := by
  unfold s219f_prime_measure
  rw [integral_finsetSum_measure]
  · simp
  · exact fun p _ => integrable_dirac (by finiteness)

private theorem s219f_integral_log_measure {t : ℝ} (ht : 2 ≤ t) (f : ℝ → ℝ) :
    (∫ y, f y ∂s219f_log_measure t) = ∫ y in (2 : ℝ)..t, f y / Real.log y := by
  unfold s219f_log_measure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f, intervalIntegral.integral_of_le ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Set.Ioc (2 : ℝ) t))]
    with y hy
  have hy0 : 0 ≤ 1 / Real.log y := one_div_nonneg.mpr (Real.log_nonneg (by linarith [hy.1]))
  rw [ENNReal.toReal_ofReal hy0, smul_eq_mul]
  ring

private theorem s219f_ae_prime_measure (t : ℝ) :
    ∀ᵐ y ∂s219f_prime_measure t, 2 ≤ y := by
  rw [s219f_prime_measure, ae_finsetSum_measure_iff]
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  rw [ae_dirac_iff measurableSet_Ici]
  exact_mod_cast hprime.two_le

private theorem s219f_ae_log_measure (t : ℝ) :
    ∀ᵐ y ∂s219f_log_measure t, 2 ≤ y :=
  (withDensity_absolutelyContinuous _ _).ae_le <|
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Set.Ioc (2 : ℝ) t))).mono
      fun _ hy => hy.1.le

private theorem s219f_integrable_bounded {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Eventually.of_forall hb)⟩

private theorem s219f_pi_split {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (i : Fin (n + 1)) (f : (Fin (n + 1) → ℝ) → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ y, f y ∂Measure.pi μ) =
      ∫ u, ∫ z, f (i.insertNth z u) ∂μ i ∂Measure.pi (fun j => μ (i.succAbove j)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hp := (measurePreserving_piFinSuccAbove μ i).symm
  let g : ℝ × (Fin n → ℝ) → ℝ := f ∘ e
  have hg : Measurable g := hf.comp e.measurable
  rw [← hp.integral_comp']
  change (∫ z, g z ∂(μ i).prod (Measure.pi (fun j => μ (i.succAbove j)))) = _
  rw [integral_prod_symm g (s219f_integrable_bounded hg (fun z => hb (e z)))]
  rfl

private theorem s219f_pi_head {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (f : (Fin (n + 1) → ℝ) → ℝ)
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ y, f y ∂Measure.pi μ) =
      ∫ z, ∫ u, f (Fin.cons z u) ∂Measure.pi (fun j => μ j.succ) ∂μ 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have hp := (measurePreserving_piFinSuccAbove μ 0).symm
  let g : ℝ × (Fin n → ℝ) → ℝ := f ∘ e
  have hg : Measurable g := hf.comp e.measurable
  rw [← hp.integral_comp']
  change (∫ z, g z ∂(μ 0).prod (Measure.pi (fun j => μ ((0 : Fin (n + 1)).succAbove j)))) = _
  rw [integral_prod g (s219f_integrable_bounded hg (fun z => hb (e z)))]
  simp only [g, e, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.zero_succAbove, cast_eq]

private theorem s219f_pi_four (μ : Fin 4 → Measure ℝ) [∀ i, IsFiniteMeasure (μ i)]
    (f : (Fin 4 → ℝ) → ℝ) (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ y, f y ∂Measure.pi μ) = ∫ a, ∫ b, ∫ c, ∫ d, f ![a,b,c,d] ∂μ 3 ∂μ 2 ∂μ 1 ∂μ 0 := by
  rw [s219f_pi_head μ f hf hb]
  apply integral_congr_ae
  filter_upwards with a
  rw [s219f_pi_head (n := 2) (fun j => μ j.succ) (fun u => f (Fin.cons a u))
    (hf.comp (by fun_prop)) (fun u => hb (Fin.cons a u))]
  apply integral_congr_ae
  filter_upwards with b
  rw [s219f_pi_head (n := 1) (fun j => μ j.succ.succ) (fun u => f (Fin.cons a (Fin.cons b u)))
    (hf.comp (by fun_prop)) (fun u => hb (Fin.cons a (Fin.cons b u)))]
  apply integral_congr_ae
  filter_upwards with c
  rw [s219f_pi_head (n := 0) (fun j => μ j.succ.succ.succ)
    (fun u => f (Fin.cons a (Fin.cons b (Fin.cons c u)))) (hf.comp (by fun_prop))
    (fun u => hb (Fin.cons a (Fin.cons b (Fin.cons c u))))]
  apply integral_congr_ae
  filter_upwards with d
  have he (u : Fin 0 → ℝ) : Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d u))) = ![a,b,c,d] := by
    funext i
    fin_cases i <;> rfl
  simp [he, measureReal_def]

private theorem s219f_kernel_measurable (ε x t : ℝ) :
    Measurable (fun u : Fin 4 → ℝ =>
      if s219fAdm ε x t (u 0) (u 1) (u 2) (u 3) then (1 : ℝ) else 0) := by
  let m : (Fin 4 → ℝ) → ℝ := fun u => u 0 * u 1 * u 2 * u 3
  have hm : Measurable m := by dsimp [m]; fun_prop
  let r (i : Fin 4) : (Fin 4 → ℝ) → ℝ := fun u => Real.log (u i) / Real.log (m u)
  have hr (i : Fin 4) : Measurable (r i) := by dsimp [r]; fun_prop
  have hpair (f g : (Fin 4 → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {u | upperPairRegion ε (f u) (g u)} := by
    unfold upperPairRegion
    refine (measurableSet_le hg hf).inter ((measurableSet_le hf measurable_const).inter
      ((measurableSet_le measurable_const hg).inter ((measurableSet_le hg measurable_const).inter ?_)))
    have hh₁ : Measurable (fun u => 2 * g u - 2 * (1 / 16 - 1 / 10 ^ 5) + ε) := by fun_prop
    have hh₂ : Measurable (fun u => |4 * f u + 3 * g u - 2|) := by fun_prop
    have hh₃ : Measurable (fun u => |4 * f u + g u - 2|) := by fun_prop
    exact ((measurableSet_le hh₁ hf).inter (measurableSet_le hf measurable_const)).union
      ((measurableSet_le hh₂ measurable_const).union (measurableSet_le hh₃ measurable_const))
  have hcov : MeasurableSet {u | upperPrimeCovered ε (r 0 u) (r 1 u) (r 2 u)} := by
    unfold upperPrimeCovered
    exact (hpair _ _ (hr 0) (hr 1)).union <|
      (hpair _ _ (hr 1) (hr 0)).union <|
      (hpair _ _ (hr 0) (hr 2)).union <|
      (hpair _ _ (hr 2) (hr 0)).union <|
      (hpair _ _ (hr 1) (hr 2)).union <|
      (hpair _ _ (hr 2) (hr 1)).union <|
      (hpair _ _ ((hr 0).add (hr 1)) (hr 2)).union <|
      (hpair _ _ (hr 2) ((hr 0).add (hr 1))).union <|
      (hpair _ _ ((hr 0).add (hr 2)) (hr 1)).union <|
      (hpair _ _ (hr 1) ((hr 0).add (hr 2))).union <|
      (hpair _ _ ((hr 1).add (hr 2)) (hr 0)).union <|
      (hpair _ _ (hr 0) ((hr 1).add (hr 2)))
  have ha : Measurable (fun u : Fin 4 → ℝ => u 0) := measurable_pi_apply 0
  have hb : Measurable (fun u : Fin 4 → ℝ => u 1) := measurable_pi_apply 1
  have hc : Measurable (fun u : Fin 4 → ℝ => u 2) := measurable_pi_apply 2
  have hd : Measurable (fun u : Fin 4 → ℝ => u 3) := measurable_pi_apply 3
  apply Measurable.ite _ measurable_const measurable_const
  unfold s219fAdm
  exact (measurableSet_lt measurable_const hm).inter <|
    (measurableSet_le hm measurable_const).inter <|
    (measurableSet_le (hm.pow_const _) hc).inter <|
    (measurableSet_lt hc hb).inter <| (measurableSet_lt hb ha).inter <|
    (measurableSet_lt ha (hm.pow_const _)).inter <| hcov.compl.inter (measurableSet_lt hc hd)

private theorem s219f_integrable_inv {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, 2 ≤ y) : Integrable (fun y : ℝ => y⁻¹) μ := by
  refine ⟨(by fun_prop : Measurable (fun y : ℝ => y⁻¹)).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1) ?_⟩
  filter_upwards [hμ] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_le_one_of_one_le₀ (by linarith)

private theorem s219f_prime_inverse_bound {t : ℝ} (ht : 2 ≤ t) :
    (∫ y : ℝ, y⁻¹ ∂s219f_prime_measure t) ≤ 1 + Real.log t := by
  rw [s219f_integral_prime_measure]
  have hfloor : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using (by linarith : 1 ≤ t))
  have hlog : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast hfloor) (Nat.floor_le (by linarith))
  have hh : ∑ k ∈ Finset.range (⌊t⌋₊ + 1), (k : ℝ)⁻¹ = ((harmonic ⌊t⌋₊ : ℚ) : ℝ) := by
    rw [Finset.sum_range_succ']
    simp [harmonic]
  have hh' := harmonic_le_one_add_log ⌊t⌋₊
  calc
    _ ≤ ∑ k ∈ Finset.range (⌊t⌋₊ + 1), (k : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ = _ := hh
    _ ≤ 1 + _ := hh'
    _ ≤ _ := by linarith

private theorem s219f_log_inverse_bound {t : ℝ} (ht : 2 ≤ t) :
    (∫ y : ℝ, y⁻¹ ∂s219f_log_measure t) ≤ (Real.log 2)⁻¹ * Real.log t := by
  rw [s219f_integral_log_measure ht]
  set g : ℝ → ℝ := fun u => (Real.log 2)⁻¹ * u⁻¹
  have hleft : IntervalIntegrable (fun y : ℝ => y⁻¹ / Real.log y) volume 2 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    have hnot : Set.Icc (2 : ℝ) t ⊆ {0}ᶜ := fun u hu => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [hu.1]
    refine (continuousOn_id.inv₀ (fun u hu => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hu.1))).div
      (Real.continuousOn_log.mono hnot) (fun u hu => (Real.log_pos (by linarith [hu.1])).ne')
  have hright : IntervalIntegrable g volume 2 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun u hu => ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hu.1)))
  calc
    _ ≤ ∫ y in (2 : ℝ)..t, g y := by
      refine intervalIntegral.integral_mono_on ht hleft hright fun u hu => ?_
      have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hu0 : 0 < u := by linarith [hu.1]
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu.1
      dsimp [g]
      rw [div_eq_mul_inv, mul_comm (Real.log 2)⁻¹]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hlog) (inv_nonneg.mpr hu0.le)
    _ = (Real.log 2)⁻¹ * Real.log (t / 2) := by
      simp only [g, intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith))
      (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))

private theorem s219f_inverse_bounds {t : ℝ} (ht : 2 ≤ t) {L : ℝ} (hL : 1 ≤ L)
    (hlogt : Real.log t ≤ 2 * L) (μ : Measure ℝ)
    (hμ : μ = s219f_prime_measure t ∨ μ = s219f_log_measure t) :
    0 ≤ (∫ y : ℝ, y⁻¹ ∂μ) ∧
      (∫ y : ℝ, y⁻¹ ∂μ) ≤ (4 + 2 / Real.log 2) * L := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 ≤ 2 / Real.log 2 := by positivity
  refine ⟨?_, ?_⟩
  · apply integral_nonneg_of_ae
    have hμ' : ∀ᵐ y ∂μ, 2 ≤ y := by
      rcases hμ with rfl | rfl
      · exact s219f_ae_prime_measure t
      · exact s219f_ae_log_measure t
    exact hμ'.mono fun u hu => inv_nonneg.mpr (by linarith)
  · rcases hμ with rfl | rfl
    · exact (s219f_prime_inverse_bound ht).trans (by nlinarith [mul_nonneg ha (by linarith : 0 ≤ L)])
    · refine (s219f_log_inverse_bound ht).trans ?_
      have h := mul_le_mul_of_nonneg_left hlogt (inv_nonneg.mpr h2.le)
      rw [div_eq_mul_inv, add_mul]
      nlinarith [h]


private noncomputable def s219f_kernel (ε x t : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  if s219fAdm ε x t (u 0) (u 1) (u 2) (u 3) then 1 else 0

private theorem s219f_kernel_norm (ε x t : ℝ) (u : Fin 4 → ℝ) :
    ‖s219f_kernel ε x t u‖ ≤ 1 := by
  unfold s219f_kernel
  split <;> simp

private noncomputable def s219f_cell_constant (A CP : ℝ) : ℝ :=
  130 * (2 ^ (129 : ℕ) + 1) + 2 ^ (129 : ℕ) * CP * (11 / 200 : ℝ) ^ (-A)

private theorem s219f_slice_discrepancy {A ε x t CP : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hA : 0 < A) (hx : 1 < x) (ht : 2 ≤ t) (hCP : 0 ≤ CP)
    (hx3 : 3 ≤ x ^ (11 / 200 : ℝ)) (hxpow : Real.log x ^ A ≤ x ^ (11 / 200 : ℝ))
    (hpnt : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      |(((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) - ∫ z in a..b, 1 / Real.log z| ≤
        CP * b * Real.log b ^ (-A))
    (i : Fin 4) (u : Fin 3 → ℝ) (hu : ∀ j, 2 ≤ u j) :
    |(∫ z, s219f_kernel ε x t (i.insertNth z u) ∂s219f_prime_measure t) -
      (∫ z, s219f_kernel ε x t (i.insertNth z u) ∂s219f_log_measure t)| ≤
      s219f_cell_constant A CP * (t * Real.log x ^ (-A)) * ∏ j, (u j)⁻¹ := by
  let k : Fin 4 → ℝ := i.insertNth 2 u
  let M := ∏ j : Fin 3, u j
  let S : ℝ → Prop := fun z =>
    let p : Fin 4 → ℝ := i.insertNth z u
    s219fAdm ε x t (p 0) (p 1) (p 2) (p 3)
  have hM : 1 ≤ M :=
    Finset.one_le_prod₀ fun j _ => (by linarith [hu j])
  have hfix (j : Fin 4) (hj : j ≠ i) : 2 ≤ k j := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [k, Fin.insertNth_apply_succAbove] using hu j
  have hprod : ∏ j ∈ Finset.univ.erase i, k j = M := by
    have h := Finset.mul_prod_erase Finset.univ k (Finset.mem_univ i)
    rw [i.prod_univ_succAbove k, show k i = 2 by simp [k]] at h
    simp only [k, Fin.insertNth_apply_succAbove] at h
    linarith
  have hsupport (z : ℝ) (hz : S z) :
      2 < z ∧ z ≤ t / M ∧ x ^ (11 / 200 : ℝ) ≤ z ∧ (11 / 200) * Real.log x ≤ Real.log z := by
    have hm0 : 0 < ∏ j ∈ Finset.univ.erase i, k j := by rw [hprod]; linarith
    have hz' : s219fAdm ε x t (Function.update k i z 0) (Function.update k i z 1)
        (Function.update k i z 2) (Function.update k i z 3) := by
      simpa only [k, S, Fin.update_insertNth] using hz
    simpa only [hprod] using s219f_slice_support hε hε8 hx.le hx3 k i hm0 hz'
  obtain ⟨R, hRcard, h2R, hBR, hsat⟩ :=
    s219f_slice_endpoints (ε := ε) (x := x) (t := t) (by linarith) (by linarith) k i hfix
  rw [hprod] at hBR
  have herror : (∃ z, S z) → 1 ≤ (t / M) * Real.log x ^ (-A) := by
    rintro ⟨z, hz⟩
    have hs := hsupport z hz
    rw [Real.rpow_neg (Real.log_pos hx).le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos (Real.log_pos hx) _)]
    simpa only [one_mul] using hxpow.trans (hs.2.2.1.trans hs.2.1)
  have herr := s219f_cell_pnt hA (Real.log_pos hx) ht (div_le_self (by linarith) hM) hCP hpnt
    h2R hBR hRcard (fun z hz => let h := hsupport z hz; ⟨h.1, h.2.1, h.2.2.2⟩) herror
    (div_nonneg (by linarith) (by linarith : 0 ≤ M)) (by simpa only [k, S, Fin.update_insertNth] using hsat)
  rw [s219f_integral_prime_measure, s219f_integral_log_measure ht]
  have hk (z : ℝ) : s219f_kernel ε x t (i.insertNth z u) = if S z then 1 else 0 := rfl
  have hlog (z : ℝ) : s219f_kernel ε x t (i.insertNth z u) / Real.log z =
      if S z then 1 / Real.log z else 0 := by
    rw [hk]
    split <;> simp
  simp_rw [hlog]
  simp only [hk]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  simpa only [s219f_primes, s219f_cell_constant, div_eq_mul_inv, M, Finset.prod_inv_distrib,
    mul_right_comm, mul_assoc, mul_left_comm, mul_comm] using herr

private theorem s219f_mixed_discrepancy {t : ℝ} (ht : 2 ≤ t) {L : ℝ} (hL : 1 ≤ L)
    (hlogt : Real.log t ≤ 2 * L) (μ ν : Fin 4 → Measure ℝ)
    [∀ j, IsFiniteMeasure (μ j)] [∀ j, IsFiniteMeasure (ν j)]
    (i : Fin 4) (hμ : ∀ j, μ j = s219f_prime_measure t ∨ μ j = s219f_log_measure t)
    (hagree : ∀ j, j ≠ i → μ j = ν j)
    (f : (Fin 4 → ℝ) → ℝ) (hf : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1)
    {E : ℝ} (hE : 0 ≤ E)
    (hslice : ∀ u : Fin 3 → ℝ, (∀ j, 2 ≤ u j) →
      |(∫ z, f (i.insertNth z u) ∂μ i) - ∫ z, f (i.insertNth z u) ∂ν i| ≤ E * ∏ j, (u j)⁻¹) :
    |(∫ u, f u ∂Measure.pi μ) - ∫ u, f u ∂Measure.pi ν| ≤ E * ((4 + 2 / Real.log 2) * L) ^ 3 := by
  rw [s219f_pi_split μ i f hf hf1, s219f_pi_split ν i f hf hf1]
  have same : (fun j : Fin 3 => ν (i.succAbove j)) = fun j => μ (i.succAbove j) :=
    funext fun j => (hagree _ (Fin.succAbove_ne _ _)).symm
  rw [same]
  let τ : Fin 3 → Measure ℝ := fun j => μ (i.succAbove j)
  have hae (j : Fin 3) : ∀ᵐ v ∂τ j, 2 ≤ v := by
    dsimp [τ]
    rcases hμ (i.succAbove j) with h | h <;> rw [h]
    · exact s219f_ae_prime_measure t
    · exact s219f_ae_log_measure t
  have hpoint : ∀ᵐ u ∂Measure.pi τ, ∀ j, 2 ≤ u j :=
    eventually_all.2 (fun j => (Measure.tendsto_eval_ae_ae (μ := τ)).eventually (hae j))
  let f₁ : (Fin 3 → ℝ) → ℝ := fun u => ∫ z, f (i.insertNth z u) ∂μ i
  let f₂ : (Fin 3 → ℝ) → ℝ := fun u => ∫ z, f (i.insertNth z u) ∂ν i
  have hmeas : Measurable (fun p : (Fin 3 → ℝ) × ℝ => f (i.insertNth p.2 p.1)) := by
    exact hf.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) i).symm.measurable.comp
      measurable_swap)
  have hInt (σ : Measure ℝ) [IsFiniteMeasure σ] :
      Integrable (fun u : Fin 3 → ℝ => ∫ z, f (i.insertNth z u) ∂σ) (Measure.pi τ) :=
    (s219f_integrable_bounded (μ := (Measure.pi τ).prod σ) hmeas (fun w => hf1 _)).integral_prod_left
  change |(∫ u, f₁ u ∂Measure.pi τ) - ∫ u, f₂ u ∂Measure.pi τ| ≤ _
  rw [← integral_sub (hInt (μ i)) (hInt (ν i)), ← Real.norm_eq_abs]
  have hInv : Integrable (fun u : Fin 3 → ℝ => ∏ j, (u j)⁻¹) (Measure.pi τ) :=
    Integrable.fintype_prod (fun j => s219f_integrable_inv (hae j))
  refine (norm_integral_le_of_norm_le (hInv.const_mul E) ?_).trans ?_
  · exact hpoint.mono fun u hu => by simpa only [Real.norm_eq_abs] using hslice u hu
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  refine mul_le_mul_of_nonneg_left ?_ hE
  have hproduct : ∏ _j : Fin 3, ((4 + 2 / Real.log 2) * L) = ((4 + 2 / Real.log 2) * L) ^ 3 := by simp
  rw [← hproduct]
  exact Finset.prod_le_prod₀
    (fun j _ => (s219f_inverse_bounds ht hL hlogt (τ j) (hμ _)).1)
    (fun j _ => (s219f_inverse_bounds ht hL hlogt (τ j) (hμ _)).2)


private noncomputable def s219f_mixed_measure (t : ℝ) (n : ℕ) (i : Fin 4) : Measure ℝ :=
  if i.val < n then s219f_prime_measure t else s219f_log_measure t

private theorem s219f_mixed_finite (t : ℝ) (n : ℕ) (i : Fin 4) :
    IsFiniteMeasure (s219f_mixed_measure t n i) := by
  unfold s219f_mixed_measure
  split
  · exact s219f_prime_measure_finite t
  · exact s219f_log_measure_finite t

private noncomputable def s219f_mixed_integral (ε x t : ℝ) (n : ℕ) : ℝ :=
  ∫ y, s219f_kernel ε x t y ∂Measure.pi (s219f_mixed_measure t n)

private theorem s219f_mixed_replacement
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      2 ≤ t ∧ ∀ i : Fin 3,
        |s219f_mixed_integral ε x t (i.val + 1) - s219f_mixed_integral ε x t i.val| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  let B := A + 3
  have hB : 0 < B := by dsimp [B]; linarith
  obtain ⟨CP, hCP⟩ := hpnt B hB
  have hP (u v : ℝ) (hu : 2 ≤ u) (hv : u ≤ v) :=
    (hCP u v hu hv).trans (show CP * v * Real.log v ^ (-B) ≤ |CP| * v * Real.log v ^ (-B)
      from mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CP) (by linarith))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
  have hlarge : ∀ᶠ x : ℝ in atTop, 3 ≤ x ^ (11 / 200 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 11 / 200)).eventually (eventually_ge_atTop 3)
  have hpow : ∀ᶠ x : ℝ in atTop, ‖Real.log x ^ B‖ ≤ 1 * ‖x ^ (11 / 200 : ℝ)‖ :=
    Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop B (by norm_num)) one_pos
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hlarge.and hpow)
  let K := s219f_cell_constant B |CP|
  let D := 4 + 2 / Real.log 2
  have hK : 0 ≤ K := by
    dsimp [K, s219f_cell_constant]
    positivity
  have hD : 0 ≤ D := by
    dsimp [D]
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let C := max 2 (max (Real.exp 1) (max x₀ (2 * K * D ^ 3)))
  refine ⟨C, le_max_left _ _, fun x hx t ht1 ht2 => ?_⟩
  have hxexp : Real.exp 1 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hxexp
  have hlogx : 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxexp
  have hxx : x₀ ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  obtain ⟨hx3, hxp⟩ := hx₀ x hxx
  have hxpow : Real.log x ^ B ≤ x ^ (11 / 200 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) B),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) (11 / 200 : ℝ)), one_mul] using hxp
  have hY0 := Real.rpow_pos_of_pos (by linarith : 0 < x) (11 / 20 + ε)
  have ht3 : 3 ≤ t := hx3.trans ((Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)).trans ht1)
  have ht : 2 ≤ t := by linarith
  have hlogt : Real.log t ≤ 2 * Real.log x := by
    have h := Real.log_le_log (by linarith : 0 < t) ht2
    rw [Real.log_mul (by norm_num) hY0.ne', Real.log_rpow (by linarith)] at h
    nlinarith [Real.log_two_lt_d9, mul_nonneg (show 0 ≤ (1 / 10 ^ 8 : ℝ) - ε by linarith)
      (show 0 ≤ Real.log x by linarith)]
  refine ⟨ht, fun i => ?_⟩
  letI (j : Fin 4) := s219f_mixed_finite t (i.val + 1) j
  letI (j : Fin 4) := s219f_mixed_finite t i.val j
  have hm (j : Fin 4) : s219f_mixed_measure t (i.val + 1) j = s219f_prime_measure t ∨
      s219f_mixed_measure t (i.val + 1) j = s219f_log_measure t := by
    unfold s219f_mixed_measure
    split <;> simp
  have hsame (j : Fin 4) (hj : j ≠ i.castSucc) :
      s219f_mixed_measure t (i.val + 1) j = s219f_mixed_measure t i.val j := by
    have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
    have hiff : j.val < i.val + 1 ↔ j.val < i.val := by omega
    simp only [s219f_mixed_measure, hiff]
  have hdiff : |s219f_mixed_integral ε x t (i.val + 1) - s219f_mixed_integral ε x t i.val| ≤
       K * (t * Real.log x ^ (-B)) * (D * Real.log x) ^ 3 := by
    have he (u : Fin 3 → ℝ) (hu : ∀ j, 2 ≤ u j) :
        |(∫ z, s219f_kernel ε x t (i.castSucc.insertNth z u)
              ∂s219f_mixed_measure t (i.val + 1) i.castSucc) -
          (∫ z, s219f_kernel ε x t (i.castSucc.insertNth z u)
              ∂s219f_mixed_measure t i.val i.castSucc)| ≤
          K * (t * Real.log x ^ (-B)) * ∏ j, (u j)⁻¹ := by
      simpa only [s219f_mixed_measure, Fin.val_castSucc, Nat.lt_add_one, ite_eq_left, lt_irrefl,
        ite_false, K] using s219f_slice_discrepancy hε hε8 hB hx1 ht (abs_nonneg CP)
          hx3 hxpow hP i.castSucc u hu
    exact s219f_mixed_discrepancy ht hlogx hlogt _ _ i.castSucc hm hsame
      (s219f_kernel ε x t) (s219f_kernel_measurable ε x t) (s219f_kernel_norm ε x t)
      (by positivity) he
  have hL : 0 < Real.log x := by linarith
  have hcancel : Real.log x ^ (-B) * Real.log x ^ (3 : ℕ) = Real.log x ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hL]
    congr 1
    dsimp [B]
    norm_num
  have hcoef : 2 * K * D ^ 3 ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  calc
    _ ≤ _ := hdiff
    _ = K * D ^ 3 * t * Real.log x ^ (-A) := by
      rw [mul_pow, ← hcancel]
      ring
    _ ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      have hnon : 0 ≤ K * D ^ 3 := by positivity
      have h := mul_le_mul_of_nonneg_left ht2 hnon
      refine mul_le_mul_of_nonneg_right (h.trans ?_) (Real.rpow_nonneg hL.le _)
      calc
        _ = (2 * K * D ^ 3) * x ^ (11 / 20 + ε) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hY0.le

private theorem s219f_kernel_inner {ε x t : ℝ} (ht : 2 ≤ t) (a b c : ℝ) :
    (∫ d, s219f_kernel ε x t ![a, b, c, d] ∂s219f_log_measure t) =
      s219fInner ε x t a b c := by
  rw [s219f_integral_log_measure ht, s219fInner]
  apply intervalIntegral.integral_congr
  intro d _
  by_cases h : s219fAdm ε x t a b c d <;> simp [s219f_kernel, h]

private theorem s219f_mixed_integral_nested (ε x t : ℝ) (n : ℕ) :
    s219f_mixed_integral ε x t n =
      ∫ a, ∫ b, ∫ c, ∫ d, s219f_kernel ε x t ![a, b, c, d]
        ∂s219f_mixed_measure t n 3 ∂s219f_mixed_measure t n 2
        ∂s219f_mixed_measure t n 1 ∂s219f_mixed_measure t n 0 := by
  letI (j : Fin 4) := s219f_mixed_finite t n j
  exact s219f_pi_four _ _ (s219f_kernel_measurable ε x t) (s219f_kernel_norm ε x t)

private theorem s219f_mixed_integral_0 {ε x t : ℝ} (ht : 2 ≤ t) :
    s219f_mixed_integral ε x t 0 =
      ∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
        s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3) := by
  rw [s219f_mixed_integral_nested]
  norm_num [s219f_mixed_measure]
  simp_rw [s219f_kernel_inner ht, s219f_integral_log_measure ht, ← intervalIntegral.integral_div]
  simp only [div_div, mul_comm, mul_assoc]

private theorem s219f_mixed_integral_1 {ε x t : ℝ} (ht : 2 ≤ t) :
    s219f_mixed_integral ε x t 1 =
      ∑ p1 ∈ s219f_primes t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
        s219fInner ε x t (p1 : ℝ) u2 u3 / (Real.log u2 * Real.log u3) := by
  rw [s219f_mixed_integral_nested]
  norm_num [s219f_mixed_measure]
  simp_rw [s219f_kernel_inner ht, s219f_integral_prime_measure, s219f_integral_log_measure ht, ← intervalIntegral.integral_div]
  <;> simp only [div_div, mul_comm, mul_left_comm, mul_assoc]

private theorem s219f_mixed_integral_2 {ε x t : ℝ} (ht : 2 ≤ t) :
    s219f_mixed_integral ε x t 2 =
      ∑ p1 ∈ s219f_primes t, ∑ p2 ∈ s219f_primes t, ∫ u3 in (2 : ℝ)..t,
        s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3 := by
  rw [s219f_mixed_integral_nested]
  norm_num [s219f_mixed_measure]
  simp_rw [s219f_kernel_inner ht, s219f_integral_prime_measure, s219f_integral_log_measure ht]

private theorem s219f_mixed_integral_3 {ε x t : ℝ} (ht : 2 ≤ t) :
    s219f_mixed_integral ε x t 3 =
      ∑ p1 ∈ s219f_primes t, ∑ p2 ∈ s219f_primes t, ∑ p3 ∈ s219f_primes t,
        s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) := by
  rw [s219f_mixed_integral_nested]
  norm_num [s219f_mixed_measure]
  simp_rw [s219f_kernel_inner ht, s219f_integral_prime_measure]

end

/-- LEAF: P0069 page 53, prime replacement in the p3 coordinate.
Replace the sum over primes p3 by integration against du3 / log u3. The other two
coordinates remain prime sums.
Apply the interval PNT on slices with the other factors fixed. CONDITIONAL on the interval PNT. -/
theorem s219f_outer_sum_p3
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
          (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, -, hC⟩ := s219f_mixed_replacement hpnt hε hε8 hA
  refine ⟨C, fun x hx t ht1 ht2 => ?_⟩
  obtain ⟨ht, hh⟩ := hC x hx t ht1 ht2
  have h := hh (2 : Fin 3)
  change |s219f_mixed_integral ε x t 3 - s219f_mixed_integral ε x t 2| ≤ _ at h
  simpa only [s219f_mixed_integral_3 ht, s219f_mixed_integral_2 ht, s219f_primes] using h

/-- LEAF: P0069 page 53, prime replacement in the p2 coordinate.
Replace the sum over primes p2 by integration against du2 / log u2. The p1
coordinate remains a prime sum and u3 is already integrated.
Apply the interval PNT on slices with the other factors fixed. CONDITIONAL on the interval PNT. -/
theorem s219f_outer_sum_p2
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3) -
          (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) u2 u3 / (Real.log u2 * Real.log u3))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, -, hC⟩ := s219f_mixed_replacement hpnt hε hε8 hA
  refine ⟨C, fun x hx t ht1 ht2 => ?_⟩
  obtain ⟨ht, hh⟩ := hC x hx t ht1 ht2
  have h := hh (1 : Fin 3)
  change |s219f_mixed_integral ε x t 2 - s219f_mixed_integral ε x t 1| ≤ _ at h
  simpa only [s219f_mixed_integral_2 ht, s219f_mixed_integral_1 ht, s219f_primes] using h

/-- LEAF: P0069 page 53, prime replacement in the p1 coordinate.
Replace the sum over primes p1 by integration against du1 / log u1. Both
u2 and u3 are already integrated.
Apply the interval PNT on slices with the other factors fixed. CONDITIONAL on the interval PNT. -/
theorem s219f_outer_sum_p1
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) u2 u3 / (Real.log u2 * Real.log u3)) -
          (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, -, hC⟩ := s219f_mixed_replacement hpnt hε hε8 hA
  refine ⟨C, fun x hx t ht1 ht2 => ?_⟩
  obtain ⟨ht, hh⟩ := hC x hx t ht1 ht2
  have h := hh (0 : Fin 3)
  change |s219f_mixed_integral ε x t 1 - s219f_mixed_integral ε x t 0| ≤ _ at h
  simpa only [s219f_mixed_integral_1 ht, s219f_mixed_integral_0 ht, s219f_primes] using h

/-- LEAF: the change of variables, P0069 page 53. HARD, measure theory, for Codex: with
m = u1 u2 u3 v and u1 = m^a, u2 = m^b, u3 = m^c, v = m^(1 - a - b - c), the Jacobian turns
du1 du2 du3 dv / (log u1 log u2 log u3 log v) into da db dc dm / (a b c (1 - a - b - c) log m);
the region s219fAdm becomes Y < m ≤ t times the deleted set with (1 - a - b - c) / c > 1, up to
null sets, so the fourfold integral is exactly d1 times the integral of 1 / log from Y to t.
For large x the lower limits 2 are below Y^c1, so they cut nothing. `hmeas` supplies Fubini. -/
theorem s219f_change_of_variables
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
      (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) =
        (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) *
          ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u := by
  obtain ⟨C, hC⟩ := s219f_change_of_variables_aux hε hε8 hmeas
  refine ⟨C, fun x hx t ht1 ht2 => ?_⟩
  have hInner : ∀ u1 u2 u3 : ℝ,
      s219fInner ε x t u1 u2 u3 =
        ∫ v in (2 : ℝ)..t,
          if (fun (ε x t u1 u2 u3 v : ℝ) =>
              x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧
              (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧
              u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧
              ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v))
                (Real.log u2 / Real.log (u1 * u2 * u3 * v))
                (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v)
            ε x t u1 u2 u3 v then 1 / Real.log v else 0 := by
    intro u1 u2 u3
    unfold s219fInner s219fAdm
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [← hC x hx t ht1 ht2]
  apply intervalIntegral.integral_congr; intro u1 _
  apply intervalIntegral.integral_congr; intro u2 _
  apply intervalIntegral.integral_congr; intro u3 _
  dsimp only
  rw [hInner u1 u2 u3]

/-- Summation of termwise bounds over a triple sum. -/
private lemma s219f_triple_abs (P : Finset ℕ) (f g w : ℕ → ℕ → ℕ → ℝ) (K : ℝ)
    (h : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, |f a b c - g a b c| ≤ K * w a b c) :
    |(∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, f a b c) - ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, g a b c| ≤
      K * ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, w a b c := by
  calc _ = |∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, (f a b c - g a b c)| := by
        simp only [Finset.sum_sub_distrib]
    _ ≤ ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, |f a b c - g a b c| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ =>
            Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, K * w a b c :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          Finset.sum_le_sum fun c hc => h a ha b hb c hc
    _ = _ := by simp only [Finset.mul_sum]

/-- The statement of `upper_self_scaled_deleted_prime_cofactor_prefix_count` of the imported
file, verbatim, assembled from the six leaves and the weight lemma with no open goal of its own. -/
theorem upper_self_scaled_deleted_prime_cofactor_prefix_count_of_leaves
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
              ((∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                         (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) -
            (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) *
              ∫ u in x ^ (11 / 20 + ε)..t, 1 / Real.log u| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨CB, hB⟩ := s219f_inner_prime_count hpnt hε hε8 (A + 3) (by linarith)
  obtain ⟨CW, hW⟩ := s219f_triple_weight_sum hε hε8
  obtain ⟨C3, h3⟩ := s219f_outer_sum_p3 hpnt hε hε8 hmeas A hA
  obtain ⟨C2, h2⟩ := s219f_outer_sum_p2 hpnt hε hε8 hmeas A hA
  obtain ⟨C1, h1⟩ := s219f_outer_sum_p1 hpnt hε hε8 hmeas A hA
  obtain ⟨CV, hV⟩ := s219f_change_of_variables hε hε8 hmeas
  refine ⟨|CB| + |CW| + |C3| + |C2| + |C1| + |CV| + 3, fun x hx t ht1 ht2 => ?_⟩
  have hn := abs_nonneg CB
  have hn2 := abs_nonneg CW
  have hn3 := abs_nonneg C3
  have hn4 := abs_nonneg C2
  have hn5 := abs_nonneg C1
  have hn6 := abs_nonneg CV
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have ht0 : 0 ≤ t := by linarith
  have hlA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hl.le _
  have hlA3 : 0 ≤ Real.log x ^ (-(A + 3)) := Real.rpow_nonneg hl.le _
  have hYl : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := mul_nonneg hY0.le hlA
  have hpow : Real.log x ^ (-(A + 3)) * Real.log x ^ (3 : ℝ) = Real.log x ^ (-A) := by
    rw [← Real.rpow_add hl]
    congr 1
    ring
  rw [s219f_prefix_sum_eq_quadruple_count hε hε8 x t hx0 ht1 ht2,
    ← hV x (by linarith [le_abs_self CV]) t ht1 ht2]
  have e1 := s219f_triple_abs ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime)
    (fun p1 p2 p3 => (((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
      s219fAdm ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ))
    (fun p1 p2 p3 => s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ))
    (fun p1 p2 p3 => t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ)))
    (|CB| * Real.log x ^ (-(A + 3))) (fun a ha b hb c hc => by
      have hb' := hB x (by linarith [le_abs_self CB]) t ht1 ht2 a b c
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
      have hw : 0 ≤ t / ((a : ℝ) * (b : ℝ) * (c : ℝ)) := by positivity
      refine le_trans hb' (le_of_le_of_eq (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self CB) hw) hlA3) (by ring)))
  have e1' : |CB| * Real.log x ^ (-(A + 3)) *
      (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), t / ((p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ))) ≤
      |CB| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
      (hW x (by linarith [le_abs_self CW]) t ht1 ht2) (mul_nonneg hn hlA3)) ?_
    rw [← hpow]
    ring
  have e3 := h3 x (by linarith [le_abs_self C3]) t ht1 ht2
  have e2 := h2 x (by linarith [le_abs_self C2]) t ht1 ht2
  have e0 := h1 x (by linarith [le_abs_self C1]) t ht1 ht2
  have m3 := mul_le_mul_of_nonneg_right (le_abs_self C3) hYl
  have m2 := mul_le_mul_of_nonneg_right (le_abs_self C2) hYl
  have m1 := mul_le_mul_of_nonneg_right (le_abs_self C1) hYl
  have tri : ∀ a b c d e B1 B2 B3 B4 : ℝ, |a - b| ≤ B1 → |b - c| ≤ B2 → |c - d| ≤ B3 →
      |d - e| ≤ B4 → |a - e| ≤ B1 + B2 + B3 + B4 := by
    intro a b c d e B1 B2 B3 B4 r1 r2 r3 r4
    have q1 := abs_sub_le a b e
    have q2 := abs_sub_le b c e
    have q3 := abs_sub_le c d e
    linarith
  refine le_trans (tri _ _ _ _ _ _ _ _ _ (le_trans e1 e1') e3 e2 e0) ?_
  linarith [m3, m2, m1, hYl, mul_nonneg hn2 hYl, mul_nonneg hn6 hYl]

end LeanLab.BHP1997.Upper312Route
