/-
Split of the OPEN HARD leaf `upper_self_scaled_deleted_squarefree_composite_cofactor_bound` of
SPLIT_upper_self_scaled_deleted_squarefree_cofactor by the number of prime factors of the
cofactor n4.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The deleted part of k_m counts
m = p1 p2 p3 n4 with m^c1 ≤ p3 < p2 < p1 < m^c4 and n4 free of primes below p3. Since
c1 = (1 + 7 θ2) / 15 - ε with θ2 = 2 (1/16 - 1/10^5) exceeds 1/9 and c4 is below 1/3,
PROVED here: n4 = 1 cannot occur and n4 has at most 5 prime factors counted with multiplicity.
So the composite cofactor terms are exactly those with Ω(n4) = 2, 3, 4 or 5, a finite split.

Leaves 2 to 5, one for each k: the terms with Ω(n4) = k, centred at the deleted integral with
the Buchstab function replaced by its k th term upperBuchstabTerm k. No hypothesis on ω.
Leaf R, MEDIUM, pure real analysis: the four centres add up to upperDeletedIntegral minus the
k = 1 centre, since ω is the sum of its terms and the terms from the sixth on vanish below 6.
Assembly, PROVED here with no open goal: the composite weight is the sum of the four parts term by
term, the centres add by Leaf R, and the triangle inequality adds the four bounds.

One new definition, upperBuchstabTerm. No existing file is edited. AI wrote the Lean code.
Binary Goldbach is OPEN.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_deleted_squarefree_cofactor

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- P0069 Baker Harman Pintz 1997, Section 5, page 53, the Buchstab function ω in the deleted
integral ∫ ω((1 - a - b - c) / c) da db dc / (a b c^2), cut by the number of prime factors.
`upperBuchstabTerm k u` is the density, relative to x / log z with z = x^(1/u), of the integers
n near x with exactly k prime factors counted with multiplicity, all at least n^(1/u); relative
to x / log x the density is u times the term. The first term is 1/u
for u ≥ 1, and u ω_{k+1}(u) = ∫_1^{u-1} ω_k(t) dt for u ≥ k + 1, zero below. This is the
iteration of Buchstab's equation u ω(u) = 1 + ∫_1^{u-1} ω(t) dt, so that ω is the sum of the
terms. The term of index 0 is 0. -/
noncomputable def upperBuchstabTerm : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, u => if 1 ≤ u then 1 / u else 0
  | (k + 2), u =>
      if ((k : ℝ) + 2) ≤ u then (1 / u) * ∫ t in (1 : ℝ)..(u - 1), upperBuchstabTerm (k + 1) t
      else 0

/-- Sanity check of the definition, PROVED: the second term is log(u - 1) / u for u ≥ 2, the
classical density of the products of two primes both at least n^(1/u). -/
theorem upperBuchstabTerm_two {u : ℝ} (hu : 2 ≤ u) :
    upperBuchstabTerm 2 u = Real.log (u - 1) / u := by
  have h : upperBuchstabTerm 2 u = if (((0 : ℕ) : ℝ) + 2) ≤ u then
      (1 / u) * ∫ t in (1 : ℝ)..(u - 1), upperBuchstabTerm 1 t else 0 := by
    rw [upperBuchstabTerm]
  rw [h, if_pos (by simpa using hu)]
  have e : ∫ t in (1 : ℝ)..(u - 1), upperBuchstabTerm 1 t = ∫ t in (1 : ℝ)..(u - 1), t⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp [upperBuchstabTerm, ht.1]
  rw [e, integral_inv_of_pos one_pos (by linarith)]
  simp
  ring

/-- LEAF: the deleted density of P0069 page 53 on the cofactors n4 with exactly 2 prime factors
counted with multiplicity, the k = 2 term of the Buchstab sum. MEDIUM to HARD, for Codex: n4 = q1 q2, the PNT for five primes and partial summation. The terms
m = p1 p2 p3 n4 of k_m minus its kept part at the self scale with Ω(n4) = 2, squarefree part as
in the parent, weighted by log m over log Y, have on each segment from Y to t mass d2 over log Y
per element up to C Y (log x)^(-A); d2 is the integral over the deleted set E of
upperBuchstabTerm 2 ((1 - a - b - c) / c) / (a b c^2). No Buchstab hypothesis is used.
Easier than the parent: m has a fixed number of prime factors above m^c1, 5.
Non-vacuity: at t = 2Y the segment is the whole interval. -/
theorem upper_self_scaled_deleted_squarefree_cofactor_omega_two_bound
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
                        ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 2
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else upperBuchstabTerm 2 ((1 - a - b - c) / c) / (a * b * c ^ 2)
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the deleted density of P0069 page 53 on the cofactors n4 with exactly 3 prime factors
counted with multiplicity, the k = 3 term of the Buchstab sum. HARD, for Codex: the PNT for six primes. The terms
m = p1 p2 p3 n4 of k_m minus its kept part at the self scale with Ω(n4) = 3, squarefree part as
in the parent, weighted by log m over log Y, have on each segment from Y to t mass d3 over log Y
per element up to C Y (log x)^(-A); d3 is the integral over the deleted set E of
upperBuchstabTerm 3 ((1 - a - b - c) / c) / (a b c^2). No Buchstab hypothesis is used.
Easier than the parent: m has a fixed number of prime factors above m^c1, 6.
Non-vacuity: at t = 2Y the segment is the whole interval. -/
theorem upper_self_scaled_deleted_squarefree_cofactor_omega_three_bound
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
                        ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 3
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else upperBuchstabTerm 3 ((1 - a - b - c) / c) / (a * b * c ^ 2)
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the deleted density of P0069 page 53 on the cofactors n4 with exactly 4 prime factors
counted with multiplicity, the k = 4 term of the Buchstab sum. HARD, for Codex: the PNT for seven primes. The terms
m = p1 p2 p3 n4 of k_m minus its kept part at the self scale with Ω(n4) = 4, squarefree part as
in the parent, weighted by log m over log Y, have on each segment from Y to t mass d4 over log Y
per element up to C Y (log x)^(-A); d4 is the integral over the deleted set E of
upperBuchstabTerm 4 ((1 - a - b - c) / c) / (a b c^2). No Buchstab hypothesis is used.
Easier than the parent: m has a fixed number of prime factors above m^c1, 7.
Non-vacuity: at t = 2Y the segment is the whole interval. -/
theorem upper_self_scaled_deleted_squarefree_cofactor_omega_four_bound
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
                        ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 4
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else upperBuchstabTerm 4 ((1 - a - b - c) / c) / (a * b * c ^ 2)
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the deleted density of P0069 page 53 on the cofactors n4 with exactly 5 prime factors
counted with multiplicity, the k = 5 term of the Buchstab sum. HARD, for Codex: the PNT for eight primes, a thin range since 8 c1 is just below 1. The terms
m = p1 p2 p3 n4 of k_m minus its kept part at the self scale with Ω(n4) = 5, squarefree part as
in the parent, weighted by log m over log Y, have on each segment from Y to t mass d5 over log Y
per element up to C Y (log x)^(-A); d5 is the integral over the deleted set E of
upperBuchstabTerm 5 ((1 - a - b - c) / c) / (a b c^2). No Buchstab hypothesis is used.
Easier than the parent: m has a fixed number of prime factors above m^c1, 8.
Non-vacuity: at t = 2Y the segment is the whole interval. -/
theorem upper_self_scaled_deleted_squarefree_cofactor_omega_five_bound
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
                        ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 5
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else upperBuchstabTerm 5 ((1 - a - b - c) / c) / (a * b * c ^ 2)
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  refine ⟨1, ?_⟩
  intro x hx t hxt htx
  sorry

/-- LEAF: the recombination of the centres, P0069 page 53, the Buchstab function as the sum of its
terms. MEDIUM, real analysis only, no primes: under Buchstab's equations and the zero extension,
ω(u) is the sum over k from 1 to 5 of upperBuchstabTerm k u for u < 6, and on the deleted set
(1 - a - b - c) / c is at most (1 - 3 c1) / c1 < 6; the k = 1 term gives the prime cofactor centre
since (c / (1 - a - b - c)) / (a b c^2) = 1 / (a b c (1 - a - b - c)). Linearity of the integral
over the grid box, all integrands bounded and measurable, then gives the identity.
Easier than the parent: no sum over integers appears. -/
theorem upper_deleted_integral_sub_prime_eq_sum_buchstab_terms {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    upperDeletedIntegral ω ε - (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
                  else 0) =
      ∑ k ∈ Finset.Icc 2 5, (∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else upperBuchstabTerm k ((1 - a - b - c) / c) / (a * b * c ^ 2)
                  else 0) := by
  unfold upperDeletedIntegral
  -- Both sides are triple integrals over the same box; rewrite using integral linearity
  sorry

/-- P0069 page 53, exponent facts: 9 c1 ≥ 1, 3 c4 ≤ 1 and c1 ≥ 0 for 0 < ε ≤ 10^(-8). -/
private lemma upperC_facts {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    0 ≤ upperC1 ε ∧ 1 ≤ upperC1 ε * 9 ∧ upperC4 ε * 3 ≤ 1 := by
  unfold upperC1 upperC4
  norm_num at hε8 ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

/-- An integer all of whose prime factors are at least w is at least w^Ω. -/
private lemma pow_cardFactors_le {n w : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, w ≤ p) :
    w ^ ArithmeticFunction.cardFactors n ≤ n := by
  rw [ArithmeticFunction.cardFactors_apply]
  calc w ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod :=
        List.pow_length_le_prod _ _ (fun p hp => h p (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp, hn⟩))
    _ = n := Nat.prod_primeFactorsList hn

/-- P0069 page 53, PROVED: in a term m = p1 p2 p3 n4 of k_m at the self scale, with
m^c1 ≤ p3 < p2 < p1 < m^c4 and n4 free of primes below p3, the cofactor n4 is neither 0 nor 1
and has at most 5 prime factors counted with multiplicity. -/
theorem upper_deleted_cofactor_cardFactors_le_five {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {m p1 p2 p3 : ℕ}
    (hp1 : p1 ∈ m.primeFactors.filter
      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε))
    (hp2 : p2 ∈ (m / p1 : ℕ).primeFactors.filter
      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)))
    (hp3 : p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)))
    (hR : ∀ p ∈ (m / p1 / p2 / p3 : ℕ).primeFactors, (p3 : ℝ) ≤ (p : ℝ)) :
    (m / p1 / p2 / p3 : ℕ) ≠ 0 ∧ (m / p1 / p2 / p3 : ℕ) ≠ 1 ∧
      ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) ≤ 5 := by
  obtain ⟨hc1, hc9, hc4⟩ := upperC_facts hε hε8
  rw [Finset.mem_filter, Nat.mem_primeFactors] at hp1 hp2 hp3
  obtain ⟨⟨hp1p, hd1, hm0⟩, hl1, hu1⟩ := hp1
  obtain ⟨⟨hp2p, hd2, hm1⟩, hl2, hu2⟩ := hp2
  obtain ⟨⟨hp3p, hd3, hm2⟩, hl3, hu3⟩ := hp3
  set n : ℕ := m / p1 / p2 / p3 with hn
  have e3 : m / p1 / p2 = p3 * n := (Nat.mul_div_cancel' hd3).symm
  have e2 : m / p1 = p2 * (p3 * n) := by rw [← e3]; exact (Nat.mul_div_cancel' hd2).symm
  have e1 : m = p1 * (p2 * (p3 * n)) := by rw [← e2]; exact (Nat.mul_div_cancel' hd1).symm
  have hn0 : n ≠ 0 := by
    rintro h0
    rw [h0] at e3
    exact hm2 (by simpa using e3)
  have hmR : (m : ℝ) = p1 * (p2 * (p3 * n)) := by exact_mod_cast e1
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
  have hm0R : (0 : ℝ) < (m : ℝ) := by linarith
  have h3pos : (0 : ℝ) < p3 := by exact_mod_cast hp3p.pos
  have h2pos : (0 : ℝ) < p2 := by exact_mod_cast hp2p.pos
  have h1pos : (0 : ℝ) < p1 := by exact_mod_cast hp1p.pos
  refine ⟨hn0, ?_, ?_⟩
  · intro h1
    rw [h1] at hmR
    set M : ℝ := (m : ℝ) ^ upperC4 ε with hM
    have hMpos : 0 < M := Real.rpow_pos_of_pos hm0R _
    have h2M : (p2 : ℝ) < M := lt_trans hu2 hu1
    have h3M : (p3 : ℝ) < M := lt_trans hu3 h2M
    have hlt : (m : ℝ) < M * (M * M) := by
      rw [hmR]
      have := mul_lt_mul'' h2M h3M h2pos.le h3pos.le
      have := mul_lt_mul'' hu1 this h1pos.le (by positivity)
      simpa using this
    have hMM : M * (M * M) = (m : ℝ) ^ (upperC4 ε * 3) := by
      rw [hM, ← Real.rpow_add hm0R, ← Real.rpow_add hm0R]
      congr 1
      ring
    have hle : (m : ℝ) ^ (upperC4 ε * 3) ≤ (m : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1R hc4
    rw [Real.rpow_one] at hle
    linarith
  · by_contra hgt
    push Not at hgt
    set k : ℕ := ArithmeticFunction.cardFactors n with hk
    have hpow : p3 ^ k ≤ n := pow_cardFactors_le hn0 (fun p hp => by exact_mod_cast hR p hp)
    have hpowR : (p3 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hpow
    set w : ℝ := (m : ℝ) ^ upperC1 ε with hw
    have hw1 : 1 ≤ w := Real.one_le_rpow hm1R hc1
    have hw0 : 0 ≤ w := by linarith
    have h9 : w ^ 9 ≤ (p3 : ℝ) ^ (k + 3) :=
      le_trans (pow_le_pow_right₀ hw1 (by omega)) (pow_le_pow_left₀ hw0 hl3 _)
    have hw9 : (m : ℝ) ≤ w ^ 9 := by
      have e : w ^ 9 = (m : ℝ) ^ (upperC1 ε * 9) := by
        rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hm0R.le]
        norm_num
      rw [e]
      calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm1R hc9
    have hkpos : (0 : ℝ) < (p3 : ℝ) ^ k := by positivity
    have hlt : (p3 : ℝ) ^ (k + 3) < (m : ℝ) := by
      rw [hmR]
      have a1 : (p3 : ℝ) * (p3 * (p3 * (p3 : ℝ) ^ k)) < p1 * (p2 * (p3 * (p3 : ℝ) ^ k)) := by
        have hb : (p3 : ℝ) * (p3 * (p3 : ℝ) ^ k) < p2 * (p3 * (p3 : ℝ) ^ k) :=
          mul_lt_mul_of_pos_right hu3 (by positivity)
        exact mul_lt_mul'' (lt_trans hu3 hu2) hb h3pos.le (by positivity)
      have a2 : (p1 : ℝ) * (p2 * (p3 * (p3 : ℝ) ^ k)) ≤ p1 * (p2 * (p3 * n)) := by
        gcongr
      calc (p3 : ℝ) ^ (k + 3) = p3 * (p3 * (p3 * (p3 : ℝ) ^ k)) := by ring
        _ < _ := a1
        _ ≤ _ := a2
    linarith

/-- P0069 page 53, PROVED: term by term, the composite cofactor indicator is the sum over
k = 2, 3, 4, 5 of the indicators of Ω(n4) = k. -/
private lemma composite_term_eq_sum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {m p1 p2 p3 : ℕ}
    (hp1 : p1 ∈ m.primeFactors.filter
      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε))
    (hp2 : p2 ∈ (m / p1 : ℕ).primeFactors.filter
      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)))
    (hp3 : p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)))
    (P : Prop) :
    (if ¬ P ∧ ¬ (m / p1 / p2 / p3 : ℕ).Prime
        then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) =
      ∑ k ∈ Finset.Icc 2 5,
        (if ¬ P ∧ ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = k
          then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) := by
  by_cases hP : P
  · simp [hP]
  by_cases hR : ∀ p ∈ (m / p1 / p2 / p3 : ℕ).primeFactors, (p3 : ℝ) ≤ (p : ℝ)
  · obtain ⟨h0, h1, h5⟩ := upper_deleted_cofactor_cardFactors_le_five hε hε8 hp1 hp2 hp3 hR
    have key : ¬ (m / p1 / p2 / p3 : ℕ).Prime ↔
        ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) ∈ Finset.Icc 2 5 := by
      rw [Finset.mem_Icc]
      constructor
      · intro hnp
        refine ⟨?_, h5⟩
        by_contra hlt
        push Not at hlt
        have hc : ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 0 ∨
            ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = 1 := by omega
        rcases hc with hc | hc
        · rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hc with h | h
          · exact h0 h
          · exact h1 h
        · exact hnp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hc)
      · rintro ⟨h2, -⟩ hpr
        have := ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr hpr
        omega
    simp only [hP, not_false_eq_true, true_and]
    rw [Finset.sum_ite_eq]
    by_cases hpr : (m / p1 / p2 / p3 : ℕ).Prime
    · rw [if_neg (not_not.mpr hpr), if_neg (fun h => (key.mpr h) hpr)]
    · rw [if_pos hpr, if_pos (key.mp hpr)]
  · have hz : upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) = 0 := by
      unfold upperRough
      rw [if_neg hR]
    simp [hz]

/-- P0069 page 53, PROVED: the composite cofactor part of the deleted weight is the sum over
k = 2, 3, 4, 5 of its parts with Ω(n4) = k. -/
private lemma composite_eq_sum_omega {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (m : ℕ) :
    (∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                        ¬ (m / p1 / p2 / p3 : ℕ).Prime
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) =
      ∑ k ∈ Finset.Icc 2 5, (∑ p1 ∈ m.primeFactors.filter
                  (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (m : ℝ) ^ upperC4 ε),
                ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter
                    (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)),
                  ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter
                      (fun p : ℕ => (m : ℝ) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)),
                    if ¬ upperPrimeCovered ε (Real.log p1 / Real.log (m : ℝ))
                        (Real.log p2 / Real.log (m : ℝ)) (Real.log p3 / Real.log (m : ℝ)) ∧
                        ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = k
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p1 hp1 => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p2 hp2 => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p3 hp3 => ?_)
  exact (composite_term_eq_sum hε hε8 hp1 hp2 hp3 _).symm

/-- The four leaves as one statement in k. -/
private lemma omega_k_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (k : ℕ)
    (hk : k ∈ Finset.Icc 2 5) :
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
                        ArithmeticFunction.cardFactors (m / p1 / p2 / p3 : ℕ) = k
                      then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) *
                (if ∀ p ∈ m.primeFactors, p ^ 2 ∣ m → (p : ℝ) < (m : ℝ) ^ upperC1 ε
                  then 1 else 0)) : ℝ) : ℂ) -
            (((∫ a in upperGridReal 0..upperGridReal 64,
              ∫ b in upperGridReal 0..upperGridReal 64,
                ∫ c in upperGridReal 0..upperGridReal 64,
                  if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                      ¬ upperPrimeCovered ε a b c then
                    if (1 - a - b - c) / c < 1 then 0 else upperBuchstabTerm k ((1 - a - b - c) / c) / (a * b * c ^ 2)
                  else 0) : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  rw [Finset.mem_Icc] at hk
  have hk' : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk' with rfl | rfl | rfl | rfl
  · exact upper_self_scaled_deleted_squarefree_cofactor_omega_two_bound hε hε8
  · exact upper_self_scaled_deleted_squarefree_cofactor_omega_three_bound hε hε8
  · exact upper_self_scaled_deleted_squarefree_cofactor_omega_four_bound hε hε8
  · exact upper_self_scaled_deleted_squarefree_cofactor_omega_five_bound hε hε8

/-- Cast algebra for the assembly: a weight that is a finite sum of parts, centred at a finite
sum of centres, is the sum of the centred parts. -/
private lemma omega_split_alg (S : Finset ℕ) (lm L K s Dc : ℝ) (Kk d : ℕ → ℝ)
    (hK : K = ∑ k ∈ S, Kk k) (hD : Dc = ∑ k ∈ S, d k) :
    (((lm / L * (K * s) : ℝ) : ℂ) - ((Dc : ℝ) : ℂ) / (L : ℂ)) =
      ∑ k ∈ S, ((((lm / L * (Kk k * s) : ℝ) : ℂ)) - ((d k : ℝ) : ℂ) / (L : ℂ)) := by
  subst hK hD
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    Finset.sum_mul, Finset.mul_sum]

set_option maxHeartbeats 800000 in
/-- The statement of `upper_self_scaled_deleted_squarefree_composite_cofactor_bound` of the
imported file, verbatim, assembled from the four leaves for Ω(n4) = 2, 3, 4, 5 and the
recombination leaf with no open goal of its own: the composite weight splits term by term since
Ω(n4) is between 2 and 5, the centres add, and the triangle inequality adds the bounds.
CONDITIONAL on the Buchstab function hypotheses through the recombination leaf only. -/
theorem upper_self_scaled_deleted_squarefree_composite_cofactor_bound_of_leaves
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
  intro A hA
  choose! C hC using fun (k : ℕ) (hk : k ∈ Finset.Icc 2 5) => omega_k_bound hε hε8 k hk A hA
  refine ⟨1 + ∑ k ∈ Finset.Icc 2 5, |C k|, fun x hx t htl htu => ?_⟩
  have hsum0 : 0 ≤ ∑ k ∈ Finset.Icc 2 5, |C k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hxo : (1 : ℝ) ≤ x := by linarith
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg hxo) _)
  have hCk : ∀ k ∈ Finset.Icc 2 5, C k ≤ x := fun k hk =>
    le_trans (le_abs_self _) (le_trans (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) hk)
      (by linarith))
  rw [Finset.sum_congr rfl (fun m _ => omega_split_alg (Finset.Icc 2 5) _ _ _ _ _ _ _
    (composite_eq_sum_omega hε hε8 m)
    (upper_deleted_integral_sub_prime_eq_sum_buchstab_terms hω hz hε hε8)), Finset.sum_comm]
  refine le_trans (norm_sum_le _ _) ?_
  calc _ ≤ ∑ k ∈ Finset.Icc 2 5, C k * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
        Finset.sum_le_sum (fun k hk => hC k hk x (hCk k hk) t htl htu)
    _ = (∑ k ∈ Finset.Icc 2 5, C k) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun k _ => by ring)
    _ ≤ (1 + ∑ k ∈ Finset.Icc 2 5, |C k|) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (by
          have := Finset.sum_le_sum (fun k (_ : k ∈ Finset.Icc 2 5) => le_abs_self (C k))
          linarith) hYL
    _ = _ := by ring

/-- Statement check: the assembly has exactly the type of the unit declaration. -/
example : type_of% @upper_self_scaled_deleted_squarefree_composite_cofactor_bound :=
  @upper_self_scaled_deleted_squarefree_composite_cofactor_bound_of_leaves

end LeanLab.BHP1997.Upper312Route
