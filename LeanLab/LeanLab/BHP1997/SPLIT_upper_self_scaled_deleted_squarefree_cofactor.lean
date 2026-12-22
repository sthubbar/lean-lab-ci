/-
Split of the OPEN HARD leaf `upper_self_scaled_deleted_squarefree_centred_prefix_bound` of
SPLIT_upper_self_scaled_deleted_centred_prefix_bound by the shape of the cofactor n4.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The deleted part of k_m counts
m = p1 p2 p3 n4 with m^c1 ≤ p3 < p2 < p1 < m^c4, n4 free of primes below p3, and the exponent
triple in the deleted set E. The paper evaluates its mass "by the PNT and partial
summation". The Buchstab function ω(u) in the density is the sum over k of the densities of the
n4 with exactly k prime factors, and its first term, k = 1, is 1/u. This file cuts there.

Leaf P, HARD: the terms with n4 a prime. The density is the k = 1 part of the deleted integral,
the triple integral over E of 1 / (a b c (1 - a - b - c)), written inline. Only the prime number
theorem for four primes is needed; no Buchstab function and no conditional input appears.
Leaf C, HARD: the terms with n4 not a prime, centred at the rest of the deleted integral.
Assembly, PROVED here with no open goal: the deleted weight is the sum of the two parts term by term,
the centres add up to upperDeletedIntegral, and the triangle inequality adds the two bounds.

This file adds no definition and edits no existing file. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_deleted_centred_prefix_bound

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-! ### Proved helper lemmas for the prime cofactor prefix count -/
/-- Measurability of the deleted set E (copied from the sibling split). -/
private lemma s219f_region_measurable (ε : ℝ) :
    MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2} := by
  have hle : ∀ f g : ℝ × ℝ × ℝ → ℝ, Continuous f → Continuous g →
      MeasurableSet {q | f q ≤ g q} := fun f g hf hg => (isClosed_le hf hg).measurableSet
  have hpair : ∀ f g : ℝ × ℝ × ℝ → ℝ, Continuous f → Continuous g →
      MeasurableSet {q | upperPairRegion ε (f q) (g q)} := by
    intro f g hf hg
    unfold upperPairRegion
    refine (hle _ _ hg hf).inter ((hle _ _ hf continuous_const).inter
      ((hle _ _ continuous_const hg).inter ((hle _ _ hg continuous_const).inter ?_)))
    refine (((hle _ _ (by fun_prop) hf).inter (hle _ _ hf continuous_const)).union
      ((hle _ _ (by fun_prop) continuous_const).union (hle _ _ (by fun_prop) continuous_const)))
  have h1 : Continuous fun q : ℝ × ℝ × ℝ => q.1 := continuous_fst
  have h2 : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  have h3 : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 := by fun_prop
  have hcov : MeasurableSet {q : ℝ × ℝ × ℝ | upperPrimeCovered ε q.1 q.2.1 q.2.2} := by
    unfold upperPrimeCovered
    exact (hpair _ _ h1 h2).union ((hpair _ _ h2 h1).union ((hpair _ _ h1 h3).union
      ((hpair _ _ h3 h1).union ((hpair _ _ h2 h3).union ((hpair _ _ h3 h2).union
      ((hpair _ _ (h1.add h2) h3).union ((hpair _ _ h3 (h1.add h2)).union
      ((hpair _ _ (h1.add h3) h2).union ((hpair _ _ h2 (h1.add h3)).union
      ((hpair _ _ (h2.add h3) h1).union (hpair _ _ h1 (h2.add h3))))))))))))
  exact (hle _ _ continuous_const h3).inter ((hle _ _ h3 h2).inter ((hle _ _ h2 h1).inter
    ((hle _ _ h1 continuous_const).inter hcov.compl)))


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
p1 and p2, with (p1, p2, p3, p4) in (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v). The map is m = p1 p2 p3 p4. A term of the unit is
1 exactly when the cofactor p4 = m / p1 / p2 / p3 is prime, p4 ≥ p3 by upperRough, and m has no
repeated prime ≥ m^c1, which excludes p4 among p1, p2, p3; the lower bounds m^c1 ≤ p1, p2 follow
from p3 < p2 < p1. Exact identity, no error term.
Non-vacuity: any x > 0 and t = x^(11/20 + ε). -/
private theorem s219f_prefix_sum_eq_quadruple_count {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (x t : ℝ) (hx : 0 < x)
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
            (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ)) := by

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
        (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ)))))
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
      try dsimp only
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
      try dsimp only at hadm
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
        (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card := by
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
            (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ)) := by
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


/-- LEAF: the innermost step, P0069 page 53, the prime number theorem for p4 with p1, p2, p3
fixed. HARD, for a PNT lane: the conditions of (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) in v are monotone or, for the twelve
groupings, piecewise linear in 1 / log m, so the admissible v form at most K intervals, K
absolute, inside (p3, t / (p1 p2 p3)]; each is counted by `hpnt`, with log v ≥ c1 log Y. When
the admissible set is not empty, t / (p1 p2 p3) > Y^c1, so the O(K) endpoint errors and the two
excluded values p1, p2 are absorbed. The error is relative to t / (p1 p2 p3), a summable form.
Non-vacuity: p1 = 5, p2 = 3, p3 = 2 is admissible for the hypotheses; both sides vanish there
for large x. -/
private theorem s219f_inner_prime_count
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ∀ p1 p2 p3 : ℕ, p1.Prime → p2.Prime → p3.Prime →
          |(((((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime).filter (fun p4 : ℕ => p4 ≠ p1 ∧ p4 ≠ p2 ∧
              (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ) (p4 : ℝ))).card : ℕ) : ℝ) -
            (fun (ε x t u1 u2 u3 : ℝ) => ∫ v in (2 : ℝ)..t, if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v then 1 / Real.log v else 0) ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)| ≤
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
  clear_value Sf
  have hInner : (fun (ε x t u1 u2 u3 : ℝ) => ∫ v in (2 : ℝ)..t, if (fun (ε x t u1 u2 u3 v : ℝ) => x ^ (11 / 20 + ε) < u1 * u2 * u3 * v ∧ u1 * u2 * u3 * v ≤ t ∧ (u1 * u2 * u3 * v) ^ upperC1 ε ≤ u3 ∧ u3 < u2 ∧ u2 < u1 ∧ u1 < (u1 * u2 * u3 * v) ^ upperC4 ε ∧ ¬ upperPrimeCovered ε (Real.log u1 / Real.log (u1 * u2 * u3 * v)) (Real.log u2 / Real.log (u1 * u2 * u3 * v)) (Real.log u3 / Real.log (u1 * u2 * u3 * v)) ∧ u3 < v) ε x t u1 u2 u3 v then 1 / Real.log v else 0) ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)
      = ∫ v in (2 : ℝ)..t, if Sf v then 1 / Real.log v else 0 := by
        apply intervalIntegral.integral_congr
        intro v _
        simp only [hSfmem v]
  rw [hInner]
  simp only [← hSfmem]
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

/-- PROVED: the accumulation of the inner errors, implicit on P0069 page 53. The weights
t / (p1 p2 p3) over all triples of primes up to t sum to t times the cube of the sum of 1 / p,
which is at most the harmonic sum, at most 1 + log t by Mathlib's `harmonic_le_one_add_log`;
with t ≤ 2 Y and log x ≥ 43 this is at most (3/5) log x, and 2 (3/5)^3 < 1. -/
private theorem s219f_triple_weight_sum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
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

/-- The product `m^a m^b m^c m^d` with `a + b + c + d = 1` is `m`, for `m > 0`. -/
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



/-- Reduction of the prime-cofactor leaf to its exact unweighted four-prime prefix estimate.
The three elementary lemmas are the Abel, segment-card, and centred-norm steps. -/
private lemma deleted_prefix_log_weight_abel (f : ℕ → ℝ) (d E Y : ℝ) (hY : 2 ≤ Y)
    (h : ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      |∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t), f m -
        d * ∫ u in Y..t, 1 / Real.log u| ≤ E) :
    ∀ t : ℝ, Y ≤ t → t ≤ 2 * Y →
      |∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t),
          Real.log (m : ℝ) * f m - d * (t - Y)| ≤ E * (Real.log (2 * Y) + 1) := by
  intro t hYt ht
  have hY0 : 0 ≤ Y := by linarith
  have ht0 : 0 ≤ t := by linarith
  set c : ℕ → ℝ := fun k => if ⌊Y⌋₊ < k then f k else 0 with hc
  set li : ℝ → ℝ := fun u => ∫ w in Y..u, 1 / Real.log w with hli
  have hF : ∀ u : ℝ, Y ≤ u → u ≤ 2 * Y → ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k =
      ∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ u), f m := by
    intro u hu1 hu2
    have hu0 : 0 ≤ u := by linarith
    rw [hc, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, le_trans h1 (Nat.floor_le_floor hu2)⟩, (Nat.le_floor_iff hu0).mp h1⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨Nat.le_floor h3, h1⟩
  have hset : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t) =
      Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, Nat.le_floor h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 (Nat.floor_le_floor ht)⟩, (Nat.le_floor_iff ht0).mp h2⟩
  have hcont : ∀ u : ℝ, 1 < u → ContinuousAt (fun w : ℝ => 1 / Real.log w) u := by
    intro u hu
    have hl : Real.log u ≠ 0 := (Real.log_pos hu).ne'
    exact continuousAt_const.div (Real.continuousAt_log (by linarith)) hl
  have hii : ∀ u : ℝ, Y ≤ u →
      IntervalIntegrable (fun w : ℝ => 1 / Real.log w) MeasureTheory.volume Y u := by
    intro u hu
    apply ContinuousOn.intervalIntegrable
    intro w hw
    rw [Set.uIcc_of_le hu] at hw
    exact (hcont w (by linarith [hw.1])).continuousWithinAt
  have hmeas : Measurable (fun w : ℝ => 1 / Real.log w) := measurable_const.div Real.measurable_log
  have hdli : ∀ u : ℝ, Y ≤ u → HasDerivAt li (1 / Real.log u) u := fun u hu =>
    intervalIntegral.integral_hasDerivAt_right (hii u hu)
      hmeas.stronglyMeasurable.stronglyMeasurableAtFilter (hcont u (by linarith))
  have hG : ∀ u ∈ Set.uIcc Y t,
      HasDerivAt (fun u => Real.log u * li u - (u - Y)) (u⁻¹ * li u) u := by
    intro u hu
    rw [Set.uIcc_of_le hYt] at hu
    have hu1 : 1 < u := by linarith [hu.1]
    have hl : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
    have h1 := (Real.hasDerivAt_log (ne_of_gt (by linarith))).mul (hdli u hu.1)
    have h2 := h1.sub ((hasDerivAt_id u).sub_const Y)
    exact h2.congr_deriv (by rw [mul_one_div_cancel hl]; ring)
  have hint1 : IntervalIntegrable (fun u => u⁻¹ * li u) MeasureTheory.volume Y t := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    have hu' := hu
    rw [Set.uIcc_of_le hYt] at hu'
    have h0 : u ≠ 0 := ne_of_gt (by linarith [hu'.1])
    exact ((continuousAt_inv₀ h0).mul (hdli u hu'.1).continuousAt).continuousWithinAt
  have hibp : ∫ u in Y..t, u⁻¹ * li u = Real.log t * li t - (t - Y) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint1]
    simp [hli]
  have hdi : MeasureTheory.IntegrableOn (deriv Real.log) (Set.Icc Y t) := by
    rw [Real.deriv_log']
    exact (continuousOn_inv₀.mono
      (fun u hu => ne_of_gt (by linarith [hu.1] : (0 : ℝ) < u))).integrableOn_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul c (f := Real.log) hY0 hYt
    (fun u hu => Real.differentiableAt_log (ne_of_gt (by linarith [hu.1]))) hdi
  have hint2 : IntervalIntegrable (fun u => u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k)
      MeasureTheory.volume Y t := by
    have h2 := integrableOn_mul_sum_Icc c (m := 0) hY0 hdi
    rw [Real.deriv_log'] at h2
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hYt).mpr h2
  have hzero : ∑ k ∈ Finset.Icc 0 ⌊Y⌋₊, c k = 0 := Finset.sum_eq_zero (fun k hk => by
    have hk' : ¬ ⌊Y⌋₊ < k := not_lt.mpr (Finset.mem_Icc.mp hk).2
    simp [hc, hk'])
  rw [hzero, mul_zero, sub_zero, ← intervalIntegral.integral_of_le hYt] at hab
  simp only [Real.deriv_log] at hab
  have hlhs : ∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t),
      Real.log (m : ℝ) * f m = ∑ k ∈ Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊, Real.log (k : ℝ) * c k := by
    rw [hset]
    exact Finset.sum_congr rfl (fun k hk => by simp [hc, (Finset.mem_Ioc.mp hk).1])
  have hR : ∀ u, Y ≤ u → u ≤ t → |(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u| ≤ E :=
    fun u h1 h2 => by
      have h3 := h u h1 (le_trans h2 ht)
      rwa [← hF u h1 (le_trans h2 ht)] at h3
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) (hR Y le_rfl hYt)
  have hsplit : ∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u) =
      (∫ u in Y..t, u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) -
        d * (Real.log t * li t - (t - Y)) := by
    rw [← hibp, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint2 (hint1.const_mul d)]
    exact intervalIntegral.integral_congr (fun u _ => by ring)
  have hbd : |∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)| ≤ E := by
    have h5 := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y) (b := t) (C := E / Y)
      (f := fun u => u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)) (fun u hu => by
        rw [Set.uIoc_of_le hYt] at hu
        have hu0 : 0 < u := by linarith [hu.1]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hu0)]
        have h1 : u⁻¹ ≤ Y⁻¹ := inv_anti₀ (by linarith) hu.1.le
        calc u⁻¹ * |(∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u| ≤ Y⁻¹ * E :=
              mul_le_mul h1 (hR u hu.1.le hu.2) (abs_nonneg _) (by positivity)
          _ = E / Y := by ring)
    rw [Real.norm_eq_abs] at h5
    refine le_trans h5 ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ t - Y), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : t - Y ≤ Y) hE0]
  rw [hlhs, hab]
  have hfin : Real.log t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) -
      (∫ u in Y..t, u⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * (t - Y) =
      Real.log t * ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) - d * li t) +
        -(∫ u in Y..t, u⁻¹ * ((∑ k ∈ Finset.Icc 0 ⌊u⌋₊, c k) - d * li u)) := by
    rw [hsplit]
    ring
  rw [hfin]
  have hlt : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hlt2 : Real.log t ≤ Real.log (2 * Y) := Real.log_le_log (by linarith) ht
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_neg, abs_mul, abs_of_nonneg hlt]
  have h6 := mul_le_mul_of_nonneg_left (hR t hYt le_rfl) hlt
  have h7 := mul_le_mul_of_nonneg_right hlt2 hE0
  linarith

private lemma deleted_prefix_segment_card (Y t : ℝ) (hY : 0 ≤ Y) (hYt : Y ≤ t) (ht : t ≤ 2 * Y) :
    |(((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t)).card : ℝ) - (t - Y)| ≤ 1 := by
  have ht0 : 0 ≤ t := le_trans hY hYt
  have hfl : ⌊Y⌋₊ ≤ ⌊t⌋₊ := Nat.floor_le_floor hYt
  have hfl2 : ⌊t⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_le_floor ht
  have hset : (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun m : ℕ => (m : ℝ) ≤ t) =
      Finset.Ioc ⌊Y⌋₊ ⌊t⌋₊ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, Nat.le_floor h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans h2 hfl2⟩, (Nat.le_floor_iff ht0).mp h2⟩
  rw [hset, Nat.card_Ioc, Nat.cast_sub hfl]
  have a1 := Nat.floor_le ht0
  have a2 := Nat.lt_floor_add_one t
  have a3 := Nat.floor_le hY
  have a4 := Nat.lt_floor_add_one Y
  rw [abs_le]
  constructor <;> linarith

private lemma deleted_prime_cofactor_core (S : Finset ℕ) (f : ℕ → ℝ) (d L t Y B : ℝ) (hL : 1 ≤ L)
    (hB : 0 ≤ B)
    (hW : |∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)| ≤ B * (L + 2))
    (hcard : |(S.card : ℝ) - (t - Y)| ≤ 1) :
    ‖∑ m ∈ S, (((Real.log (m : ℝ) / L * f m : ℝ) : ℂ) - ((d : ℝ) : ℂ) / ((L : ℝ) : ℂ))‖ ≤
      3 * B + |d| := by
  have hL0 : 0 < L := by linarith
  have hcast : (∑ m ∈ S, (((Real.log (m : ℝ) / L * f m : ℝ) : ℂ) - ((d : ℝ) : ℂ) / ((L : ℝ) : ℂ)))
      = ((∑ m ∈ S, (Real.log (m : ℝ) / L * f m - d / L) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hsum : ∑ m ∈ S, Real.log (m : ℝ) / L * f m = (1 / L) * ∑ m ∈ S, Real.log (m : ℝ) * f m := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => by ring)
  have e : ∑ m ∈ S, (Real.log (m : ℝ) / L * f m - d / L) =
      (1 / L) * (∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)) +
        (d / L) * ((t - Y) - (S.card : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum]
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, e]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / L), abs_div, abs_of_pos hL0]
  have h1 : 1 / L * |∑ m ∈ S, Real.log (m : ℝ) * f m - d * (t - Y)| ≤ 3 * B := by
    calc _ ≤ 1 / L * (B * (L + 2)) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ ≤ 1 / L * (B * (3 * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB) (by positivity)
      _ = 3 * B := by field_simp
  have h2 : |d| / L * |(t - Y) - (S.card : ℝ)| ≤ |d| := by
    have hc : |(t - Y) - (S.card : ℝ)| ≤ 1 := by rw [abs_sub_comm]; exact hcard
    calc _ ≤ |d| / L * 1 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ ≤ |d| := by rw [mul_one]; exact div_le_self (abs_nonneg d) hL
  linarith

set_option maxHeartbeats 800000 in
private lemma deleted_prime_bound_of_prefix
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hprefix :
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
                C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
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
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := hprefix (A + 1) (by linarith)
  obtain ⟨C2, hC2⟩ := upper_self_scaled_power_saving hε hε8 A hA
    |∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0|
  refine ⟨max C2 (Real.exp 2) + 3 * |C1| + |C2|, fun x hx t htl htu => ?_⟩
  have hm0 : (0 : ℝ) ≤ max C2 (Real.exp 2) := le_trans (Real.exp_pos 2).le (le_max_right _ _)
  have hxC2 : C2 ≤ x := by
    linarith [le_max_left C2 (Real.exp 2), abs_nonneg C1, abs_nonneg C2]
  have hxe : Real.exp 2 ≤ x := by
    linarith [le_max_right C2 (Real.exp 2), abs_nonneg C1, abs_nonneg C2]
  have hxC1 : C1 ≤ x := by
    linarith [le_abs_self C1, abs_nonneg C1, abs_nonneg C2]
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hlx : 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hxe
    rwa [Real.log_exp] at this
  have hL : 1 ≤ Real.log (x ^ (11 / 20 + ε)) := by
    rw [Real.log_rpow hx0]
    nlinarith
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hY2 : 2 ≤ x ^ (11 / 20 + ε) := by
    have h1 := Real.add_one_le_exp (Real.log (x ^ (11 / 20 + ε)))
    rw [Real.exp_log hY0] at h1
    linarith
  have hlA0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by linarith) _
  have hlA1 : Real.log x ^ (-(A + 1)) ≤ Real.log x ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlA10 : 0 ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 ≤ |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := by positivity
  have hpre : ∀ s : ℝ, x ^ (11 / 20 + ε) ≤ s → s ≤ 2 * x ^ (11 / 20 + ε) → _ ≤
      |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := fun s hs1 hs2 =>
    le_trans (hC1 x hxC1 s hs1 hs2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1) hY0.le) hlA10)
  have hW := deleted_prefix_log_weight_abel _ _ _ _ hY2 hpre t htl htu
  have hlog2 : Real.log (2 * x ^ (11 / 20 + ε)) + 1 ≤ Real.log (x ^ (11 / 20 + ε)) + 2 := by
    rw [Real.log_mul (by norm_num) hY0.ne']
    linarith [Real.log_two_lt_d9]
  have hW' := le_trans hW (mul_le_mul_of_nonneg_left hlog2 hB0)
  have hcard := deleted_prefix_segment_card (x ^ (11 / 20 + ε)) t hY0.le htl htu
  refine le_trans (deleted_prime_cofactor_core _ _ _ _ t (x ^ (11 / 20 + ε)) _ hL hB0 hW' hcard) ?_
  have hc1 : upperC1 ε ≤ 1 := by unfold upperC1; norm_num; linarith
  have hYp : (1 : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hd := hC2 x hxC2
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := mul_nonneg hY0.le hlA0
  have h3 : |C1| * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) ≤
      |C1| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlA1 hY0.le) (abs_nonneg _)
  have h4 : ∀ D : ℝ, 0 ≤ D → D * (x ^ (11 / 20 + ε)) ^ (1 - upperC1 ε) ≤
      C2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) → D ≤ C2 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    fun D hD h => by nlinarith [mul_le_mul_of_nonneg_left hYp hD]
  have h5 := h4 _ (abs_nonneg _) hd
  have h6 : C2 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≤
      |C2| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hYL
  have h7 : 0 ≤ max C2 (Real.exp 2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
    mul_nonneg hm0 hYL
  calc _ ≤ 3 * (|C1| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A))) +
        |C2| * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by linarith
    _ ≤ (max C2 (Real.exp 2) + 3 * |C1| + |C2|) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
        linarith
    _ = _ := by ring

/-- Cast algebra for the assembly: a weight that is a sum of two parts, centred at `d`, is the sum
of the two parts centred at `d1` and at `d - d1`. -/
private lemma cofactor_split_alg (lm L k s dp dc d d1 : ℝ) (h : k = dp + dc) :
    (((lm / L * (k * s) : ℝ) : ℂ) - ((d : ℝ) : ℂ) / (L : ℂ)) =
      ((((lm / L * (dp * s) : ℝ) : ℂ) - ((d1 : ℝ) : ℂ) / (L : ℂ)) +
        (((lm / L * (dc * s) : ℝ) : ℂ) - (((d - d1 : ℝ)) : ℂ) / (L : ℂ))) := by
  subst h
  push_cast
  ring

/-- The deleted weight at the self scale is its prime cofactor part plus its composite cofactor
part, term by term in the triple sum of P0069 page 53. -/
private lemma deleted_eq_prime_add_composite (ε : ℝ) (m : ℕ) :
    upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m =
      (∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                         (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) +
      (∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                        ¬ (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) := by
  unfold upperK upperKept
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p1 _ => ?_)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p2 _ => ?_)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p3 _ => ?_)
  by_cases hc : upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
      (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ))
  · simp [hc]
  · by_cases hp : (m / p1 / p2 / p3 : ℕ).Prime
    · simp [hc, hp]
    · simp [hc, hp]

/-- LEAF: the prime cofactor part of the deleted density, P0069 page 53, the k = 1 term of the
Buchstab sum. HARD, for Codex: the terms m = p1 p2 p3 p4 of k_m minus its kept part at the self
scale, p4 a prime, m with no repeated prime factor p ≥ m^c1, weighted by log m over log Y, have on
each segment from Y to t mass d1 over log Y per element up to C Y (log x)^(-A), where d1 is the
integral over the deleted set E of 1 / (a b c (1 - a - b - c)). The PNT with de
la Vallee Poussin error for the four primes and partial summation; no Buchstab function.
Easier than the parent: n4 is a prime and no hypothesis on ω is used.
Non-vacuity: at t = 2Y the segment is the whole interval. -/
theorem upper_self_scaled_deleted_squarefree_prime_cofactor_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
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
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  refine deleted_prime_bound_of_prefix (ε := ε) hε hε8 ?_
  intro A hA
  -- Exact remaining input: the unweighted four-prime prefix count against d1 times li(Y,t).
  sorry

/-- LEAF: the composite cofactor part of the deleted density, P0069 page 53, the terms k ≥ 2 of
the Buchstab sum. HARD, for Codex: the terms m = p1 p2 p3 n4 of k_m minus its kept part at the
self scale with n4 not a prime, m with no repeated prime factor p ≥ m^c1, weighted by log m over
log Y, have on each segment from Y to t mass upperDeletedIntegral minus d1, over log Y, per
element up to C Y (log x)^(-A); d1 is the prime cofactor density of the first leaf. Induction on
the number of prime factors of n4 by Buchstab's identity, the PNT at each step.
Easier than the parent: the k = 1 term is removed.
Non-vacuity: at t = 2Y the segment is the whole interval. -/
theorem upper_self_scaled_deleted_squarefree_composite_cofactor_bound
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                        ¬ (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            ((upperDeletedIntegral ω ε - (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  -- Route: split Ω(n4) = 2,3,4,5 via SPLIT_upper_self_scaled_deleted_composite_cofactor_omega,
  -- recombine centres with Buchstab sum of terms. That child imports this file, so it cannot be
  -- used here. Its five leaves and the recombination leaf remain open. h4 and h9 are Dirichlet
  -- polynomial mean values and do not supply Buchstab summatory asymptotics.
  intro A hA
  set d1 : ℝ :=
    ∫ a in upperGridReal 0..upperGridReal 64,
      ∫ b in upperGridReal 0..upperGridReal 64,
        ∫ c in upperGridReal 0..upperGridReal 64,
          if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
              ¬ upperPrimeCovered ε a b c then
            if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
          else 0
  set dC : ℝ := upperDeletedIntegral ω ε - d1
  obtain ⟨Cps, hps⟩ := upper_self_scaled_power_saving hε hε8 A hA |dC|
  refine ⟨max Cps (Real.exp 2), fun x hx t htl htu => ?_⟩
  have hxe : Real.exp 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hxC : Cps ≤ x := le_trans (le_max_left _ _) hx
  have hlx : (2 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2) hxe
    rwa [Real.log_exp] at this
  have hL : (1 : ℝ) ≤ Real.log (x ^ (11 / 20 + ε)) := by
    rw [Real.log_rpow hx0]
    nlinarith
  have hY0 : (0 : ℝ) < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  -- Remaining: centred log-weighted prefix for the composite cofactor weight. Missing: Buchstab
  -- summatory asymptotics for Ω(n4) = k ≥ 2 at the self scale, or the five omega leaves plus
  -- recombination in the child split. Mathlib has IsBuchstab as a Prop in this lab only; Loogle
  -- returns unknown identifier Buchstab. Not FALSE.
  have _ := hps x hxC
  have _ := hL
  have _ := hY0
  have _ := htl
  have _ := htu
  have _ := hlx
  have _ := h4
  have _ := h9
  have _ := hω
  have _ := hz
  sorry

set_option maxHeartbeats 800000 in
/-- The statement of `upper_self_scaled_deleted_squarefree_centred_prefix_bound` of the imported
file, verbatim, assembled from the prime cofactor leaf and the composite cofactor leaf with no
open goal of its own: the weight splits term by term, the centres add, the triangle inequality adds
the bounds. -/
theorem upper_self_scaled_deleted_squarefree_centred_prefix_bound_of_leaves
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((Real.log (m : ℝ) / Real.log (x ^ (11 / 20 + ε)) *
              ((upperK ε (m : ℝ) m - upperKept ε (m : ℝ) m) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            ((upperDeletedIntegral ω ε : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ := upper_self_scaled_deleted_squarefree_prime_cofactor_bound hε hε8 A hA
  obtain ⟨C2, hC2⟩ :=
    upper_self_scaled_deleted_squarefree_composite_cofactor_bound h4 h9 hω hz hε hε8 A hA
  refine ⟨max (max C1 C2) 1 + |C1| + |C2|, fun x hx t htl htu => ?_⟩
  have hab : 0 ≤ |C1| + |C2| := by positivity
  have hmx : max (max C1 C2) 1 ≤ x := by linarith
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left C1 C2) (le_max_left _ 1)) hmx
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right C1 C2) (le_max_left _ 1)) hmx
  have hxo : (1 : ℝ) ≤ x := le_trans (le_max_right _ 1) hmx
  have e1 := hC1 x hx1 t htl htu
  have e2 := hC2 x hx2 t htl htu
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg hxo) _)
  have hc : C1 + C2 ≤ max (max C1 C2) 1 + |C1| + |C2| := by
    have : (0:ℝ) ≤ max (max C1 C2) 1 := le_trans (by norm_num) (le_max_right _ 1)
    linarith [le_abs_self C1, le_abs_self C2]
  rw [Finset.sum_congr rfl (fun m _ => cofactor_split_alg _ _ _ _ _ _ (upperDeletedIntegral ω ε)
    (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0)
    (deleted_eq_prime_add_composite ε m)), Finset.sum_add_distrib]
  refine le_trans (norm_add_le _ _) ?_
  calc _ ≤ C1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
        C2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := add_le_add e1 e2
    _ = (C1 + C2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ (max (max C1 C2) 1 + |C1| + |C2|) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right hc hYL
    _ = _ := by ring

/-- Statement check: the assembly has exactly the type of the unit declaration. -/
example : type_of% @upper_self_scaled_deleted_squarefree_centred_prefix_bound :=
  @upper_self_scaled_deleted_squarefree_centred_prefix_bound_of_leaves


/-! ### One-dimensional quadrature and variation bookkeeping (next missing lemmas) -/

private lemma one_div_log_intervalIntegrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => 1 / Real.log u) MeasureTheory.volume a b := by
  have hc : ContinuousOn (fun u : ℝ => 1 / Real.log u) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact Real.continuousOn_log.mono (fun u hu => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hu.1])
    · intro u hu
      simp only [Set.mem_Icc] at hu
      exact (Real.log_pos (by linarith [hu.1])).ne'
  exact hc.intervalIntegrable

/-- Quadrature error of the step approximation on unit intervals: the sum over `n` of the
distance between `1/log n` and the integral of `1/log` on `[n, n+1]` telescopes. -/
private lemma unit_quadrature_sum_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N,
      |∫ u in (n : ℝ)..((n : ℝ) + 1), (1 / Real.log u - 1 / Real.log (n : ℝ))| ≤
      1 / Real.log 2 := by
  have hterm : ∀ n ∈ Finset.Icc 2 N,
      |∫ u in (n : ℝ)..((n : ℝ) + 1), (1 / Real.log u - 1 / Real.log (n : ℝ))| ≤
        1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hint : IntervalIntegrable (fun u : ℝ => 1 / Real.log u) MeasureTheory.volume
        (n : ℝ) ((n : ℝ) + 1) := one_div_log_intervalIntegrable hn2 hle
    have hconst : ∀ c : ℝ, IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume
        (n : ℝ) ((n : ℝ) + 1) := fun c => intervalIntegrable_const
    have hbound1 : ∀ u ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
        1 / Real.log u ≤ 1 / Real.log (n : ℝ) := by
      intro u hu
      have hu2 : (2 : ℝ) ≤ u := le_trans hn2 hu.1
      have hlogs : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hlogu : (0 : ℝ) < Real.log u := Real.log_pos (by linarith)
      exact one_div_le_one_div_of_le hlogs (Real.log_le_log (by linarith) hu.1)
    have hbound2 : ∀ u ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
        1 / Real.log ((n : ℝ) + 1) ≤ 1 / Real.log u := by
      intro u hu
      have hu2 : (2 : ℝ) ≤ u := le_trans hn2 hu.1
      have hlogs : (0 : ℝ) < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
      have hlogu : (0 : ℝ) < Real.log u := Real.log_pos (by linarith)
      exact one_div_le_one_div_of_le hlogu (Real.log_le_log (by linarith) hu.2)
    have hcint : ∀ c : ℝ, ∫ u in (n : ℝ)..((n : ℝ) + 1), c = c := by
      intro c
      rw [intervalIntegral.integral_const]
      simp
    have hupper : ∫ u in (n : ℝ)..((n : ℝ) + 1), 1 / Real.log u ≤ 1 / Real.log (n : ℝ) := by
      have h := intervalIntegral.integral_mono_on hle hint (hconst (1 / Real.log (n : ℝ))) hbound1
      rwa [hcint] at h
    have hlower : 1 / Real.log ((n : ℝ) + 1) ≤
        ∫ u in (n : ℝ)..((n : ℝ) + 1), 1 / Real.log u := by
      have h := intervalIntegral.integral_mono_on hle (hconst (1 / Real.log ((n : ℝ) + 1))) hint
        hbound2
      rwa [hcint] at h
    have hsub : ∫ u in (n : ℝ)..((n : ℝ) + 1),
        (1 / Real.log u - 1 / Real.log (n : ℝ)) =
        (∫ u in (n : ℝ)..((n : ℝ) + 1), 1 / Real.log u) - 1 / Real.log (n : ℝ) := by
      rw [intervalIntegral.integral_sub hint (hconst _), hcint]
    rw [hsub, abs_of_nonpos (by linarith), neg_sub]
    linarith
  refine le_trans (Finset.sum_le_sum hterm) ?_
  have htele : ∑ n ∈ Finset.Icc 2 N, (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1))
      = 1 / Real.log 2 - 1 / Real.log ((N : ℝ) + 1) := by
    have hIcc : Finset.Icc 2 N = (Finset.range (N - 1)).image (fun k => k + 2) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨n - 2, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (fun a _ b h => by omega)]
    have h2 : ∑ k ∈ Finset.range (N - 1),
        (1 / Real.log (((k + 2 : ℕ) : ℝ)) - 1 / Real.log (((k + 2 : ℕ) : ℝ) + 1)) =
        ∑ k ∈ Finset.range (N - 1), ((fun n : ℕ => 1 / Real.log ((n : ℝ) + 2)) k -
          (fun n : ℕ => 1 / Real.log ((n : ℝ) + 2)) (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      push_cast
      ring
    have h3 : ∑ k ∈ Finset.range (N - 1),
        ((fun n : ℕ => 1 / Real.log ((n : ℝ) + 2)) k -
          (fun n : ℕ => 1 / Real.log ((n : ℝ) + 2)) (k + 1)) =
        1 / Real.log 2 - 1 / Real.log ((N : ℝ) + 1) := by
      have h := Finset.sum_range_sub (fun n : ℕ => 1 / Real.log ((n : ℝ) + 2)) (N - 1)
      have h' : ∑ k ∈ Finset.range (N - 1),
          ((fun n : ℕ => 1 / Real.log ((n : ℝ) + 2)) k -
            (fun n : ℕ => 1 / Real.log ((n : ℝ) + 2)) (k + 1))
          = -((fun n : ℕ => 1 / Real.log ((n : ℝ) + 2)) (N - 1) -
              (fun n : ℕ => 1 / Real.log ((n : ℝ) + 2)) 0) := by
        rw [← h, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h']
      have hN1 : (N - 1 : ℕ) + 2 = N + 1 := by omega
      have hcast : ((N - 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 1 := by exact_mod_cast hN1
      simp only [Nat.cast_zero, zero_add]
      rw [hcast]
      ring
    rw [h2, h3]
  rw [htele]
  have hpos : (0 : ℝ) ≤ 1 / Real.log ((N : ℝ) + 1) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_nonneg zero_le_one (Real.log_nonneg (by linarith))
  linarith

/-- Bound on the number of unit intervals on which a predicate of variation at most `J` is not
constant: the witnesses of the bad intervals give a monotone sequence with that many jumps. -/
private lemma bad_unit_card_le {φ : ℝ → Prop} [DecidablePred φ] {t J : ℝ}
    (hvar : ∀ (m : ℕ) (x : ℕ → ℝ), Monotone x → (∀ i, 2 ≤ x i ∧ x i ≤ t) →
      ∑ i ∈ Finset.range m,
        |(if φ (x (i + 1)) then (1 : ℝ) else 0) - (if φ (x i) then (1 : ℝ) else 0)| ≤ J)
    (N : ℕ) (hN : 2 ≤ N) (hNt : (N : ℝ) ≤ t)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 2 ≤ n ∧ n + 1 ≤ N)
    (hw : ∀ n ∈ S, ∃ u : ℝ, (n : ℝ) ≤ u ∧ u ≤ (n : ℝ) + 1 ∧ φ u ≠ φ (n : ℝ)) :
    (S.card : ℝ) ≤ J := by
  classical
  set k := S.card with hk
  have hk' : S.card = k := hk.symm
  let a : ℕ → ℝ := fun n => if h : n ∈ S then min (Classical.choose (hw n h)) (n : ℝ) else (N : ℝ)
  let b : ℕ → ℝ := fun n => if h : n ∈ S then max (Classical.choose (hw n h)) (n : ℝ) else (N : ℝ)
  have hab : ∀ n ∈ S, a n < b n ∧ (n : ℝ) ≤ a n ∧ b n ≤ (n : ℝ) + 1 ∧ φ (a n) ≠ φ (b n) := by
    intro n hn
    have hu1 : (n : ℝ) ≤ Classical.choose (hw n hn) := (Classical.choose_spec (hw n hn)).1
    have hu2 : Classical.choose (hw n hn) ≤ (n : ℝ) + 1 :=
      (Classical.choose_spec (hw n hn)).2.1
    have hune : φ (Classical.choose (hw n hn)) ≠ φ (n : ℝ) :=
      (Classical.choose_spec (hw n hn)).2.2
    have h1 : a n = min (Classical.choose (hw n hn)) (n : ℝ) := by simp only [a, dif_pos hn]
    have h2 : b n = max (Classical.choose (hw n hn)) (n : ℝ) := by simp only [b, dif_pos hn]
    have hne : Classical.choose (hw n hn) ≠ (n : ℝ) := fun h => hune (by rw [h])
    rw [h1, h2]
    refine ⟨?_, le_min hu1 le_rfl, max_le hu2 (by linarith), ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hlt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hlt
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hune
      · rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact fun h => hune h.symm
  let e : Fin k → ℕ := fun j => S.orderEmbOfFin hk' j
  have hemono : StrictMono e := fun i j hij => (S.orderEmbOfFin hk').strictMono hij
  have hemem : ∀ j, e j ∈ S := fun j => S.orderEmbOfFin_mem hk' j
  have hmemv : ∀ j : Fin k, 2 ≤ e j ∧ e j + 1 ≤ N := fun j => hS (e j) (hemem j)
  let Af : ℕ → ℝ := fun m => if h : m < k then a (e ⟨m, h⟩) else (N : ℝ)
  let Bf : ℕ → ℝ := fun m => if h : m < k then b (e ⟨m, h⟩) else (N : ℝ)
  let x : ℕ → ℝ := fun i =>
    if i < 2 * k then (if i % 2 = 0 then Af (i / 2) else Bf (i / 2)) else (N : ℝ)
  have hxval : ∀ i : ℕ, i < 2 * k →
      x i = (if i % 2 = 0 then Af (i / 2) else Bf (i / 2)) := by
    intro i hi
    simp only [x, if_pos hi]
  have hxN : ∀ i : ℕ, ¬ i < 2 * k → x i = (N : ℝ) := by
    intro i hi
    simp only [x, if_neg hi]
  have hAf : ∀ (m : ℕ) (hm : m < k), Af m = a (e ⟨m, hm⟩) := by
    intro m hm
    simp only [Af, dif_pos hm]
  have hBf : ∀ (m : ℕ) (hm : m < k), Bf m = b (e ⟨m, hm⟩) := by
    intro m hm
    simp only [Bf, dif_pos hm]
  have hx2 : ∀ i, 2 ≤ x i ∧ x i ≤ t := by
    intro i
    by_cases hi : i < 2 * k
    · have h1 : i / 2 < k := by omega
      rw [hxval i hi]
      by_cases hpar : i % 2 = 0
      · rw [if_pos hpar, hAf (i / 2) h1]
        obtain ⟨ha1, ha2, ha3, -⟩ := hab (e ⟨i / 2, h1⟩) (hemem _)
        obtain ⟨he1, he2⟩ := hmemv ⟨i / 2, h1⟩
        have h6 : (2 : ℝ) ≤ (e ⟨i / 2, h1⟩ : ℝ) := by exact_mod_cast he1
        have h7 : (e ⟨i / 2, h1⟩ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast he2
        constructor <;> linarith
      · rw [if_neg hpar, hBf (i / 2) h1]
        obtain ⟨ha1, ha2, ha3, -⟩ := hab (e ⟨i / 2, h1⟩) (hemem _)
        obtain ⟨he1, he2⟩ := hmemv ⟨i / 2, h1⟩
        have h6 : (2 : ℝ) ≤ (e ⟨i / 2, h1⟩ : ℝ) := by exact_mod_cast he1
        have h7 : (e ⟨i / 2, h1⟩ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast he2
        constructor <;> linarith
    · rw [hxN i hi]
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      exact ⟨by linarith, hNt⟩
  have hxsucc : ∀ i : ℕ, x i ≤ x (i + 1) := by
    intro i
    by_cases hi : i < 2 * k
    · have h1 : i / 2 < k := by omega
      by_cases hpar : i % 2 = 0
      · have hi1 : i + 1 < 2 * k := by omega
        have hx1 : x i = Af (i / 2) := by rw [hxval i hi, if_pos hpar]
        have hx2' : x (i + 1) = Bf (i / 2) := by
          rw [hxval (i + 1) hi1, if_neg (by omega : ¬ ((i + 1) % 2 = 0))]
          congr 1
          omega
        rw [hx1, hx2', hAf (i / 2) h1, hBf (i / 2) h1]
        exact le_of_lt (hab (e ⟨i / 2, h1⟩) (hemem _)).1
      · have hx1 : x i = Bf (i / 2) := by rw [hxval i hi, if_neg hpar]
        by_cases hlt2 : i + 1 < 2 * k
        · have hpar1 : (i + 1) % 2 = 0 := by omega
          have hx2' : x (i + 1) = Af ((i + 1) / 2) := by rw [hxval (i + 1) hlt2, if_pos hpar1]
          have hA2 : Af ((i + 1) / 2) = a (e ⟨i / 2 + 1, by omega⟩) := by
            rw [hAf ((i + 1) / 2) (by omega)]
            exact congrArg (fun z : Fin k => a (e z)) (Fin.ext (by
              show (i + 1) / 2 = i / 2 + 1
              omega))
          rw [hx1, hx2', hA2, hBf (i / 2) h1]
          have hb : b (e ⟨i / 2, h1⟩) ≤ (e ⟨i / 2, h1⟩ : ℝ) + 1 :=
            (hab (e ⟨i / 2, h1⟩) (hemem _)).2.2.1
          have ha : ((e ⟨i / 2 + 1, by omega⟩ : ℕ) : ℝ) ≤ a (e ⟨i / 2 + 1, by omega⟩) :=
            (hab (e ⟨i / 2 + 1, by omega⟩) (hemem _)).2.1
          have hmono : e ⟨i / 2, h1⟩ < e ⟨i / 2 + 1, by omega⟩ :=
            hemono (by simp only [Fin.lt_def]; omega)
          have hcast : ((e ⟨i / 2, h1⟩ : ℕ) : ℝ) + 1 ≤
              ((e ⟨i / 2 + 1, by omega⟩ : ℕ) : ℝ) := by exact_mod_cast hmono
          linarith
        · have hx2' : x (i + 1) = (N : ℝ) := hxN (i + 1) (by omega)
          rw [hx1, hx2', hBf (i / 2) h1]
          have hb : b (e ⟨i / 2, h1⟩) ≤ (e ⟨i / 2, h1⟩ : ℝ) + 1 :=
            (hab (e ⟨i / 2, h1⟩) (hemem _)).2.2.1
          have he2 := (hmemv ⟨i / 2, h1⟩).2
          have hcast : ((e ⟨i / 2, h1⟩ : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast he2
          linarith
    · have hx1 : x i = (N : ℝ) := hxN i hi
      have hx2' : x (i + 1) = (N : ℝ) := hxN (i + 1) (by omega)
      rw [hx1, hx2']
  have hxmono : Monotone x := monotone_nat_of_le_succ hxsucc
  have hpair : ∀ j : Fin k,
      x (2 * (j : ℕ)) = a (e j) ∧ x (2 * (j : ℕ) + 1) = b (e j) := by
    intro j
    have hj : (j : ℕ) < k := j.isLt
    constructor
    · rw [hxval (2 * (j : ℕ)) (by omega), if_pos (by omega : (2 * (j : ℕ)) % 2 = 0),
        hAf (2 * (j : ℕ) / 2) (by omega)]
      refine congrArg (fun z : Fin k => a (e z)) (Fin.ext ?_)
      show 2 * (j : ℕ) / 2 = (j : ℕ)
      omega
    · rw [hxval (2 * (j : ℕ) + 1) (by omega),
        if_neg (by omega : ¬ ((2 * (j : ℕ) + 1) % 2 = 0)),
        hBf ((2 * (j : ℕ) + 1) / 2) (by omega)]
      refine congrArg (fun z : Fin k => b (e z)) (Fin.ext ?_)
      show (2 * (j : ℕ) + 1) / 2 = (j : ℕ)
      omega
  have hsum_ge : (k : ℝ) ≤ ∑ i ∈ Finset.range (2 * k),
      |(if φ (x (i + 1)) then (1 : ℝ) else 0) - (if φ (x i) then (1 : ℝ) else 0)| := by
    let g : ℕ → ℝ := fun i =>
      |(if φ (x (i + 1)) then (1 : ℝ) else 0) - (if φ (x i) then (1 : ℝ) else 0)|
    have hsub : (Finset.range k).image (fun j => 2 * j) ⊆ Finset.range (2 * k) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      simp only [Finset.mem_range] at hj ⊢
      omega
    have hge : ∀ j ∈ Finset.range k, g (2 * j) = 1 := by
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      have hp := hpair ⟨j, hj'⟩
      dsimp only [g]
      rw [hp.1, hp.2]
      have hne := (hab (e ⟨j, hj'⟩) (hemem _)).2.2.2
      have hval : (if φ (b (e ⟨j, hj'⟩)) then (1 : ℝ) else 0) -
          (if φ (a (e ⟨j, hj'⟩)) then (1 : ℝ) else 0) = 1 ∨
          (if φ (b (e ⟨j, hj'⟩)) then (1 : ℝ) else 0) -
          (if φ (a (e ⟨j, hj'⟩)) then (1 : ℝ) else 0) = -1 := by
        by_cases hb : φ (b (e ⟨j, hj'⟩)) <;> by_cases ha : φ (a (e ⟨j, hj'⟩)) <;>
          simp [hb, ha] at hne ⊢
      rcases hval with h | h <;> rw [h] <;> norm_num
    calc (k : ℝ) = ∑ j ∈ Finset.range k, g (2 * j) := by
          rw [Finset.sum_congr rfl hge]
          simp
      _ = ∑ i ∈ (Finset.range k).image (fun j => 2 * j), g i :=
          (Finset.sum_image (fun a _ b h => by omega)).symm
      _ ≤ ∑ i ∈ Finset.range (2 * k), g i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => abs_nonneg _)
  have hle := hvar (2 * k) x hxmono hx2
  linarith

end LeanLab.BHP1997.Upper312Route
