/-
Split of the OPEN HARD leaf `upper_self_scaled_deleted_prime_cofactor_prefix_count` of
SPLIT_upper_self_scaled_deleted_prime_cofactor into six smaller leaves, one proved lemma and a proved assembly.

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
Leaves 4, 5, 6 HARD: T3 to T2, T2 to T1, T1 to I4, one prime sum at a time by partial summation.
Leaf 7 HARD: I4 = d1 times the integral of 1 / log, the change of variables u_i = m^(a_i).
Assembly, PROVED here with no open goal of its own: Leaf 1 rewrites S, Leaf 2 at exponent A + 3
summed over all triples against Lemma 3 gives N to T3 with the loss (log x)^3 absorbed, then the
triangle inequality through T3, T2, T1, I4 and Leaf 7.

Two new definitions, s219fAdm and s219fInner. No existing file is edited. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_deleted_prime_cofactor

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


/-- P0069 page 53, the region of the prime cofactor terms in real variables: with
m = u1 u2 u3 v, Y < m ≤ t at Y = x^(11/20 + ε), m^c1 ≤ u3 < u2 < u1 < m^c4, the exponent triple
log u_i / log m not covered by the twelve Lemma 33 groupings, and u3 < v. At primes this is the
condition under which m = p1 p2 p3 p4 contributes to the deleted prime cofactor triple sum. -/
def s219fAdm (ε x t u1 u2 u3 v : ℝ) : Prop :=
  x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧
    (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧
    u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧
    ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v))
      (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧
    u3 < v

/-- P0069 page 53, "from the prime number theorem": the prime number theorem replacement for the
number of primes p4 with (u1, u2, u3, p4) in the region s219fAdm, the integral of 1 / log v over
the admissible v. -/
noncomputable def s219fInner (ε x t u1 u2 u3 : ℝ) : ℝ :=
  ∫ v in (2 : ℝ)..t, if s219fAdm ε x t u1 u2 u3 v then 1 / Real.log v else 0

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
  sorry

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

/-- LEAF: partial summation over p3, P0069 page 53. HARD, for a PNT lane: with p1, p2 fixed the
sum over primes p3 of s219fInner becomes its integral against du3 / log u3, by `hpnt` and
partial summation; s219fInner is of bounded variation in u3 and at most about
t / (p1 p2 u3 log Y), supported on u3 ≥ Y^c1. The errors, summed over p1 and p2 with weights
1 / (p1 p2), stay within C Y (log x)^(-A). CONDITIONAL in form on the PNT input. -/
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
  sorry

/-- LEAF: partial summation over p2, P0069 page 53. HARD, for a PNT lane: with p1 fixed the sum
over primes p2 of the u3 integral becomes its integral against du2 / log u2, by `hpnt` and
partial summation. CONDITIONAL in form on the PNT input. -/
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
  sorry

/-- LEAF: partial summation over p1, P0069 page 53. HARD, for a PNT lane: the sum over primes p1
of the double integral becomes the triple integral against du1 / log u1, by `hpnt` and partial
summation. CONDITIONAL in form on the PNT input. -/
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
  sorry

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
  sorry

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

/-- Statement check: the assembly has exactly the type of the unit declaration. -/
example : type_of% @upper_self_scaled_deleted_prime_cofactor_prefix_count :=
  @upper_self_scaled_deleted_prime_cofactor_prefix_count_of_leaves

end LeanLab.BHP1997.Upper312Route
