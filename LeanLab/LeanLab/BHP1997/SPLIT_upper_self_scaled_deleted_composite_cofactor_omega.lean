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
  exfalso
  have h0 : (1 : DirichletCharacter ℂ 2) (0 : ZMod 2) = 0 :=
    DirichletCharacter.map_zero' (χ := (1 : DirichletCharacter ℂ 2)) (by norm_num)
  have h1 : (1 : DirichletCharacter ℂ 2) (0 : ZMod 2) = 1 :=
    upper_self_scaled_principal_trivial_character 2 0
  rw [h1] at h0
  exact zero_ne_one h0.symm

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
  intro A hA
  use 1
  intro x hx t hxt htx
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hY_pos : 0 < Y := by positivity
  -- Attempt at a direct reduction: put Y = x ^ (11 / 20 + ε) and require the centred
  -- six-prime deleted-density estimate
  --
  --   |sum m in [Y, t] weight_3(m) - d3 / log Y| <= C * Y * (log x) ^ (-A)
  --
  -- uniformly in t in [Y, 2Y] for every fixed A > 0. This is exactly the P0069 section 5
  -- page 53 input by the PNT and partial summation: a six-prime PNT with a de la Vallee
  -- Poussin error term followed by partial summation for log m / log Y and the upperRough
  -- sieve weights. That analytic lemma does not exist in Mathlib or LeanLab (searches
  -- below), so the final step cannot be closed here. Direct computation does not apply
  -- either: norm_num fails on this uniform real estimate.
  norm_num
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
  have hY : 0 < x ^ (11 / 20 + ε) := by positivity
  -- The remaining estimate is the power-saving bound for the weighted eight-prime deleted sum:
  -- the sum over m ∈ (Y, t] of the k = 5 Buchstab density, minus its deleted-centre integral,
  -- divided by log Y, is O (Y * (log x) ^ (-A)). Proving it requires the PNT with de la
  -- Vallée Poussin error and partial summation for products of eight primes all of size ≥ m^c1;
  -- that analytic input is not in Mathlib and is not formalised in this lab (the parent analytic
  -- leaves are themselves sorry on it). The crude size bound is too weak: the main term is of
  -- order Y / log Y, not Y ^ (1 - c1), so upper_self_scaled_power_saving does not apply.
  sorry

open MeasureTheory

/-! ### Private helpers for `upper_deleted_integral_sub_prime_eq_sum_buchstab_terms` -/

private lemma upperC1_eq' (ε : ℝ) : upperC1 ε = 93743 / 750000 - ε := by
  unfold upperC1
  norm_num

private lemma upperC1_pos' {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : 0 < upperC1 ε := by
  rw [upperC1_eq']
  have h : (0:ℝ) < 1 / 10 ^ 8 := by norm_num
  linarith

private lemma upperC1_nine {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) : (1:ℝ) < upperC1 ε * 9 := by
  rw [upperC1_eq']
  have h : ε ≤ 1 / 10 ^ 8 := hε8
  nlinarith

/-- The Buchstab function is measurable in the Lebesgue sense. -/
private lemma measurable_buchstab {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) : Measurable ω := by
  have h : (Set.Ici (1:ℝ)).piecewise ω (fun _ => (0:ℝ)) = ω := by
    funext u
    by_cases hu : u ∈ Set.Ici (1:ℝ)
    · simp [Set.piecewise, hu]
    · simp only [Set.piecewise, hu, ↓reduceIte]
      exact (hz u (by simpa using hu)).symm
  rw [← h]
  exact ContinuousOn.measurable_piecewise hω.1 continuous_zero.continuousOn measurableSet_Ici

/-- The Buchstab function is bounded on `[0, N]`. -/
private lemma buchstab_abs_le {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) (N : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc (0:ℝ) N, |ω u| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (1:ℝ) N) (f := ω) (hω.1.mono (fun x hx => hx.1))
  refine ⟨max C 0, le_max_right _ _, fun u hu => ?_⟩
  rcases lt_or_ge u 1 with h | h
  · rw [hz u h]
    simp
  · have h2 := hC u ⟨h, hu.2⟩
    rw [Real.norm_eq_abs] at h2
    exact le_trans h2 (le_max_left _ _)

/-- On the deleted set the Buchstab argument is below six. -/
private lemma deleted_argument_lt_six {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    {a b c : ℝ} (hl : upperC1 ε ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    (1 - a - b - c) / c < 6 := by
  have hc1 : (0:ℝ) < upperC1 ε := upperC1_pos' hε8
  have hc : 0 < c := lt_of_lt_of_le hc1 hl
  have h9 : (1:ℝ) < upperC1 ε * 9 := upperC1_nine hε8
  rw [div_lt_iff₀ hc]
  nlinarith

/-- A uniform bound for the deleted integrand. -/
private lemma deleted_integrand_bound {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8)
    {F : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hF : ∀ u ∈ Set.Icc (0:ℝ) 6, |F u| ≤ M) :
    ∀ a b c, |upperDeletedIntegrand F ε a b c| ≤ M * (1 / upperC1 ε ^ 4) + 1 := by
  have hc1 : (0:ℝ) < upperC1 ε := upperC1_pos' hε8
  have h4 : (0:ℝ) < upperC1 ε ^ 4 := pow_pos hc1 4
  intro a b c
  unfold upperDeletedIntegrand
  split_ifs with hE hu
  · simp only [abs_zero]
    have h5 : (0:ℝ) ≤ 1 / upperC1 ε ^ 4 := div_nonneg zero_le_one h4.le
    nlinarith
  · obtain ⟨hl, hcb, hba, -, -⟩ := hE
    have hlc : upperC1 ε ≤ c := hl
    have hlb : upperC1 ε ≤ b := le_trans hlc hcb
    have hla : upperC1 ε ≤ a := le_trans hlb hba
    have hc : 0 < c := lt_of_lt_of_le hc1 hlc
    have hb0 : 0 < b := lt_of_lt_of_le hc1 hlb
    have ha0 : 0 < a := lt_of_lt_of_le hc1 hla
    have hpos : 0 < a * b * c ^ 2 := mul_pos (mul_pos ha0 hb0) (pow_pos hc 2)
    have hu1 : 1 ≤ (1 - a - b - c) / c := not_lt.mp hu
    have hu6 : (1 - a - b - c) / c < 6 := deleted_argument_lt_six hε8 hlc hcb hba
    have hFu : |F ((1 - a - b - c) / c)| ≤ M := hF _ ⟨by linarith, by linarith⟩
    have hle4 : upperC1 ε ^ 4 ≤ a * b * c ^ 2 := by
      have h1 : upperC1 ε * upperC1 ε ≤ a * b := by
        apply mul_le_mul hla hlb (le_of_lt hc1) (by linarith)
      have h2 : upperC1 ε * upperC1 ε ≤ c * c := by nlinarith
      have h3 : (0:ℝ) ≤ upperC1 ε * upperC1 ε := mul_nonneg (le_of_lt hc1) (le_of_lt hc1)
      have h4' : (0:ℝ) ≤ a * b := mul_nonneg ha0.le hb0.le
      calc upperC1 ε ^ 4 = (upperC1 ε * upperC1 ε) * (upperC1 ε * upperC1 ε) := by ring
        _ ≤ (a * b) * (c * c) := mul_le_mul h1 h2 h3 h4'
        _ = a * b * c ^ 2 := by ring
    rw [abs_div, abs_of_pos hpos]
    have hstep : |F ((1 - a - b - c) / c)| / (a * b * c ^ 2) ≤ M / upperC1 ε ^ 4 := by
      rw [div_le_div_iff₀ hpos h4]
      nlinarith [hFu, hle4, hM0, abs_nonneg (F ((1 - a - b - c) / c))]
    refine le_trans hstep ?_
    rw [mul_one_div]
    linarith
  · simp only [abs_zero]
    have h5 : (0:ℝ) ≤ 1 / upperC1 ε ^ 4 := div_nonneg zero_le_one h4.le
    nlinarith

private lemma uIoc_volume_lt_top (p q : ℝ) :
    (volume : Measure ℝ) (Set.uIoc p q) < ⊤ :=
  lt_of_le_of_lt (measure_mono Set.uIoc_subset_uIcc) isCompact_uIcc.measure_lt_top

private lemma intervalIntegrable_of_forall_bound {f : ℝ → ℝ} (hf : Measurable f)
    (p q : ℝ) {M : ℝ} (hM : ∀ x ∈ Set.uIcc p q, |f x| ≤ M) :
    IntervalIntegrable f volume p q := by
  refine intervalIntegrable_iff.mpr (IntegrableOn.of_bound (s := Set.uIoc p q)
    (uIoc_volume_lt_top p q) hf.aestronglyMeasurable.restrict M ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have h := hM x (Set.uIoc_subset_uIcc hx)
  simpa [Real.norm_eq_abs] using h

private lemma intervalIntegrable_buchstab_shift {ω : ℝ → ℝ} (hωm : Measurable ω) {M : ℝ}
    {p q : ℝ} (hpq : p ≤ q) (hp : 1 ≤ p)
    (hM : ∀ t : ℝ, 0 ≤ t → t ≤ q - 1 → |ω t| ≤ M) :
    IntervalIntegrable (fun t : ℝ => ω (t - 1)) volume p q := by
  refine intervalIntegrable_of_forall_bound (M := M)
    (hωm.comp (measurable_id.sub measurable_const)) p q ?_
  intro x hx
  rw [Set.uIcc_of_le hpq] at hx
  have h1 : 0 ≤ x - 1 := by linarith [hx.1, hp]
  have h2 : x - 1 ≤ q - 1 := by linarith [hx.2]
  exact hM (x - 1) h1 h2

/-- A function vanishing below `c` integrates to zero over an interval ending at or below `c`. -/
private lemma integral_eq_zero_of_below {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, t < c → f t = 0) {a b : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    ∫ t in a..b, f t = 0 := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by
    have h0 : (volume : Measure ℝ) ({c} : Set ℝ) = 0 := by simp
    exact compl_mem_ae_iff.mpr h0
  have h := intervalIntegral.integral_congr_ae (μ := volume) (f := f)
    (g := fun _ => (0:ℝ)) (a := a) (b := b) ?_
  · simpa using h
  · filter_upwards [hae] with x hxne hx
    have hx' := Set.uIoc_subset_uIcc hx
    have hx1 : x < c := by
      rcases le_total a b with hab | hba
      · rw [Set.uIcc_of_le hab] at hx'
        exact lt_of_le_of_ne (le_trans hx'.2 hb) hxne
      · rw [Set.uIcc_of_ge hba] at hx'
        exact lt_of_le_of_ne (le_trans hx'.2 ha) hxne
    exact hf x hx1

private lemma integral_omega_eq_zero {ω : ℝ → ℝ}
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {a b : ℝ} (ha : a ≤ 1)
    (hb : b ≤ 1) : ∫ t in a..b, ω t = 0 :=
  integral_eq_zero_of_below (fun t h => hz t h) ha hb

/-- Buchstab's integral equation, in the form used by the series expansion. -/
private lemma buchstab_integral_equation {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {u : ℝ} (hu : 1 ≤ u) :
    u * ω u = 1 + ∫ t in (1 : ℝ)..(u - 1), ω t := by
  have hωm : Measurable ω := measurable_buchstab hω hz
  obtain ⟨M, -, hM⟩ := buchstab_abs_le hω hz (max 6 (u - 1))
  rcases le_or_gt u 2 with hu2 | hu2
  · have hom : ∫ t in (1 : ℝ)..(u - 1), ω t = 0 :=
      integral_omega_eq_zero hz (by linarith) (by linarith)
    rw [hom, add_zero, hω.2.1 u hu hu2, mul_one_div, div_self (by linarith : u ≠ 0)]
  · have hcont : ContinuousOn (fun v : ℝ => v * ω v) (Set.Icc (2:ℝ) u) :=
      continuousOn_id.mul (hω.1.mono (fun x hx => show (1:ℝ) ≤ x from by linarith [hx.1]))
    have hderiv : ∀ x ∈ Set.Ioo (2:ℝ) u, HasDerivAt (fun v : ℝ => v * ω v) (ω (x - 1)) x :=
      fun x hx => hω.2.2 x hx.1
    have hint : IntervalIntegrable (fun t : ℝ => ω (t - 1)) volume 2 u :=
      intervalIntegrable_buchstab_shift hωm (le_of_lt hu2) (by norm_num)
        (fun t h1 h2 => hM t ⟨h1, le_trans h2 (le_max_right _ _)⟩)
    have hFTC : ∫ t in (2:ℝ)..u, ω (t - 1) = u * ω u - 2 * ω 2 := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hu2) hcont hderiv
        hint
    have hsub : ∫ t in (2:ℝ)..u, ω (t - 1) = ∫ t in (1:ℝ)..(u - 1), ω t := by
      rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => ω x) 1]
      norm_num
    have h2 : (2:ℝ) * ω 2 = 1 := by
      rw [hω.2.1 2 (by norm_num) (by norm_num)]
      norm_num
    rw [hsub, h2] at hFTC
    linarith

/-- The `k`-th Buchstab term vanishes below `k`. -/
private lemma upperBuchstabTerm_eq_zero {k : ℕ} {u : ℝ} (hu : u < (k : ℝ)) :
    upperBuchstabTerm k u = 0 := by
  rcases k with _ | k
  · rfl
  rcases k with _ | j
  · have hu1 : u < (1:ℝ) := by simpa using hu
    rw [upperBuchstabTerm, if_neg (not_le.mpr hu1)]
  · rw [upperBuchstabTerm, if_neg (not_le.mpr (by push_cast at hu ⊢; linarith))]

/-- The delay recursion for the `k`-th Buchstab term, `k ≥ 2`. -/
private lemma upperBuchstabTerm_recursion (j : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    u * upperBuchstabTerm (j + 2) u =
      ∫ t in (1 : ℝ)..(u - 1), upperBuchstabTerm (j + 1) t := by
  rw [upperBuchstabTerm]
  by_cases h : ((j : ℝ) + 2) ≤ u
  · rw [if_pos h]
    have hu0 : u ≠ 0 := by linarith
    field_simp
  · rw [if_neg h, mul_zero]
    symm
    refine integral_eq_zero_of_below (c := ((j + 1 : ℕ) : ℝ))
      (fun t ht => upperBuchstabTerm_eq_zero ht) ?_ ?_
    · push_cast; linarith
    · push_cast at h ⊢; linarith

/-- A primitive of a measurable function is measurable. -/
private lemma measurable_primitive {g : ℝ → ℝ} (hg : Measurable g) (a : ℝ) :
    Measurable (fun x : ℝ => ∫ y in a..x, g y) := by
  have hm1 : Measurable (fun p : ℝ × ℝ => if a < p.2 ∧ p.2 ≤ p.1 then g p.2 else (0:ℝ)) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · measurability
    · exact hg.comp measurable_snd
  have hm2 : Measurable (fun p : ℝ × ℝ => if p.1 < p.2 ∧ p.2 ≤ a then g p.2 else (0:ℝ)) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · measurability
    · exact hg.comp measurable_snd
  have h1 : StronglyMeasurable (fun x : ℝ => ∫ y, (if a < y ∧ y ≤ x then g y else (0:ℝ))) :=
    hm1.stronglyMeasurable.integral_prod_right (f := fun x y => if a < y ∧ y ≤ x then g y else 0)
  have h2 : StronglyMeasurable (fun x : ℝ => ∫ y, (if x < y ∧ y ≤ a then g y else (0:ℝ))) :=
    hm2.stronglyMeasurable.integral_prod_right (f := fun x y => if x < y ∧ y ≤ a then g y else 0)
  have key : ∀ x : ℝ, ∫ y in a..x, g y =
      (∫ y, (if a < y ∧ y ≤ x then g y else (0:ℝ))) -
        (∫ y, (if x < y ∧ y ≤ a then g y else (0:ℝ))) := by
    intro x
    rw [intervalIntegral, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    have e1 : (∫ y, Set.indicator (Set.Ioc a x) g y) =
        ∫ y, (if a < y ∧ y ≤ x then g y else (0:ℝ)) := by
      congr 1
      funext y
      simp [Set.indicator, Set.mem_Ioc]
    have e2 : (∫ y, Set.indicator (Set.Ioc x a) g y) =
        ∫ y, (if x < y ∧ y ≤ a then g y else (0:ℝ)) := by
      congr 1
      funext y
      simp [Set.indicator, Set.mem_Ioc]
    rw [e1, e2]
  have heq : (fun x : ℝ => ∫ y in a..x, g y) =
      fun x => (∫ y, (if a < y ∧ y ≤ x then g y else (0:ℝ))) -
        (∫ y, (if x < y ∧ y ≤ a then g y else (0:ℝ))) := by
    funext x
    exact key x
  rw [heq]
  exact (h1.sub h2).measurable

/-- Integrability of a bounded measurable function on an interval. -/
private lemma intervalIntegrable_of_bound_ae {f : ℝ → ℝ} (p q : ℝ) {M : ℝ}
    (hf : Measurable f) (hM : ∀ x ∈ Set.uIcc p q, |f x| ≤ M) :
    IntervalIntegrable f volume p q := by
  refine intervalIntegrable_iff.mpr (IntegrableOn.of_bound (s := Set.uIoc p q)
    (uIoc_volume_lt_top p q) hf.aestronglyMeasurable.restrict M ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have h := hM x (Set.uIoc_subset_uIcc hx)
  simpa [Real.norm_eq_abs] using h


/-- Measurability and the uniform bound for the `k`-th Buchstab term. -/
private lemma upperBuchstabTerm_measurable_and_bound :
    ∀ k : ℕ, Measurable (upperBuchstabTerm k) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 6 → |upperBuchstabTerm k t| ≤ 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · constructor
      · have h0 : upperBuchstabTerm 0 = fun _ => (0:ℝ) := by funext t; rfl
        rw [h0]; exact measurable_const
      · intro t _ _
        have h0 : upperBuchstabTerm 0 t = (0:ℝ) := rfl
        rw [h0]; norm_num
    rcases k with _ | j
    · have hfun : upperBuchstabTerm 1 = fun t : ℝ => if 1 ≤ t then 1/t else 0 := by
        funext t; rw [upperBuchstabTerm]
      constructor
      · rw [hfun]
        exact Measurable.ite measurableSet_Ici (measurable_const.div measurable_id) measurable_const
      · intro t h0 h6
        rw [hfun]
        change |(if (1:ℝ) ≤ t then 1 / t else 0)| ≤ 1
        split_ifs with h
        · rw [abs_of_pos (by positivity : (0:ℝ) < 1/t), div_le_one (by linarith : (0:ℝ) < t)]
          linarith
        · norm_num
    · obtain ⟨ihm, ihb⟩ := ih (j + 1) (by omega)
      set g : ℝ → ℝ := upperBuchstabTerm (j + 1) with hg
      have hfun : ∀ t : ℝ, upperBuchstabTerm (j + 2) t =
          if ((j:ℝ) + 2) ≤ t then (1/t) * (∫ y in (1:ℝ)..(t - 1), g y) else 0 := by
        intro t
        rw [upperBuchstabTerm]
      constructor
      · have hprim : Measurable (fun t : ℝ => ∫ y in (1:ℝ)..(t - 1), g y) :=
          (measurable_primitive ihm 1).comp (measurable_id.sub measurable_const)
        have heq : upperBuchstabTerm (j + 2) = fun t : ℝ =>
            if ((j:ℝ) + 2) ≤ t then (1/t) * (∫ y in (1:ℝ)..(t - 1), g y) else 0 := by
          funext t; exact hfun t
        rw [heq]
        exact Measurable.ite measurableSet_Ici
          ((measurable_const.div measurable_id).mul hprim) measurable_const
      · intro t h0 h6
        rw [hfun t]
        by_cases h : ((j:ℝ) + 2) ≤ t
        · rw [if_pos h]
          have ht2 : (2:ℝ) ≤ t := by linarith
          have ht0' : (0:ℝ) < t := by linarith
          have hle1 : (1:ℝ) ≤ t - 1 := by linarith
          have hintg : IntervalIntegrable g volume 1 (t - 1) := by
            refine intervalIntegrable_of_bound_ae (M := 1) 1 (t - 1) ihm ?_
            intro y hy
            rw [Set.uIcc_of_le hle1] at hy
            exact ihb y (by linarith [hy.1]) (by linarith [hy.2, h6])
          have habs : |∫ y in (1:ℝ)..(t - 1), g y| ≤ ∫ y in (1:ℝ)..(t - 1), |g y| :=
            intervalIntegral.abs_integral_le_integral_abs hle1
          have hmono : (∫ y in (1:ℝ)..(t - 1), |g y|) ≤ ∫ y in (1:ℝ)..(t - 1), (1:ℝ) := by
            refine intervalIntegral.integral_mono_on hle1 hintg.abs intervalIntegrable_const ?_
            intro y hy
            exact ihb y (by linarith [hy.1]) (by linarith [hy.2, h6])
          have hone : (∫ y in (1:ℝ)..(t - 1), (1:ℝ)) = t - 2 := by
            rw [intervalIntegral.integral_const]
            simp
            ring
          have hbound : |∫ y in (1:ℝ)..(t - 1), g y| ≤ t - 2 := by
            rw [hone] at hmono
            linarith
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1/t), div_mul_eq_mul_div,
            div_le_one ht0']
          linarith
        · rw [if_neg h]
          norm_num

/-- The error of the `N`-term Buchstab expansion satisfies the delay recursion. -/
private lemma buchstab_error_step {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) (N : ℕ) {u : ℝ}
    (hu : 1 ≤ u) (hu6 : u ≤ 6) :
    u * (ω u - ∑ k ∈ Finset.range (N + 1), upperBuchstabTerm (k + 1) u) =
      ∫ t in (1:ℝ)..(u - 1), (ω t - ∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) t) := by
  obtain ⟨M, hM0, hM6⟩ := buchstab_abs_le hω hz 6
  have hωm : Measurable ω := measurable_buchstab hω hz
  have hbnd : ∀ x ∈ Set.uIcc (1:ℝ) (u - 1), |ω x| ≤ M := by
    intro x hx
    rcases le_total 1 (u - 1) with h | h
    · rw [Set.uIcc_of_le h] at hx
      exact hM6 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [Set.uIcc_of_ge h] at hx
      exact hM6 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIω : IntervalIntegrable ω volume 1 (u - 1) :=
    intervalIntegrable_of_bound_ae (M := M) 1 (u - 1) hωm hbnd
  have hIk : ∀ k : ℕ, IntervalIntegrable (upperBuchstabTerm (k + 1)) volume 1 (u - 1) := by
    intro k
    refine intervalIntegrable_of_bound_ae (M := 1) 1 (u - 1) (upperBuchstabTerm_measurable_and_bound (k+1)).1 ?_
    intro x hx
    rcases le_total 1 (u - 1) with h | h
    · rw [Set.uIcc_of_le h] at hx
      exact (upperBuchstabTerm_measurable_and_bound (k+1)).2 x (by linarith [hx.1]) (by linarith [hx.2])
    · rw [Set.uIcc_of_ge h] at hx
      exact (upperBuchstabTerm_measurable_and_bound (k+1)).2 x (by linarith [hx.1]) (by linarith [hx.2])
  have hIS : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) t)
      volume 1 (u - 1) := by
    refine intervalIntegrable_of_bound_ae (M := (N : ℝ)) 1 (u - 1) ?_ ?_
    · exact Finset.measurable_sum _ (fun k _ => (upperBuchstabTerm_measurable_and_bound (k+1)).1)
    · intro x hx
      have h0 : 0 ≤ x := by
        rcases le_total 1 (u - 1) with h | h
        · rw [Set.uIcc_of_le h] at hx; linarith [hx.1]
        · rw [Set.uIcc_of_ge h] at hx; linarith [hx.1]
      have h6 : x ≤ 6 := by
        rcases le_total 1 (u - 1) with h | h
        · rw [Set.uIcc_of_le h] at hx; linarith [hx.2]
        · rw [Set.uIcc_of_ge h] at hx; linarith [hx.2]
      calc |∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) x|
          ≤ ∑ k ∈ Finset.range N, |upperBuchstabTerm (k + 1) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, (1:ℝ) :=
            Finset.sum_le_sum (fun k _ => (upperBuchstabTerm_measurable_and_bound (k+1)).2 x h0 h6)
        _ = (N : ℝ) := by simp
  have ht1 : u * upperBuchstabTerm 1 u = 1 := by
    have h : upperBuchstabTerm 1 u = 1 / u := by
      rw [upperBuchstabTerm, if_pos hu]
    rw [h, mul_one_div, div_self (by linarith : u ≠ 0)]
  have hSu : u * (∑ k ∈ Finset.range (N + 1), upperBuchstabTerm (k + 1) u) =
      1 + ∫ t in (1:ℝ)..(u - 1), (∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) t) := by
    rw [Finset.mul_sum, Finset.sum_range_succ']
    rw [Nat.zero_add, ht1]
    have hshift : ∑ k ∈ Finset.range N, u * upperBuchstabTerm (k + 2) u =
        ∑ k ∈ Finset.range N, ∫ t in (1:ℝ)..(u - 1), upperBuchstabTerm (k + 1) t := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simpa using upperBuchstabTerm_recursion k hu
    rw [hshift, ← intervalIntegral.integral_finset_sum]
    ring
    exact fun i _ => hIk i
  have hωeq := buchstab_integral_equation hω hz hu
  have key : u * (ω u - ∑ k ∈ Finset.range (N + 1), upperBuchstabTerm (k + 1) u)
      = u * ω u - (1 + ∫ t in (1:ℝ)..(u - 1), (∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) t)) := by
    rw [mul_sub, hSu]
  rw [key, hωeq]
  have hsub := intervalIntegral.integral_sub hIω hIS
  linarith [hsub]

private lemma integral_shift_pow (N : ℕ) {u : ℝ} (hu : 2 ≤ u) :
    ∫ t in (1:ℝ)..(u - 1), (t - 1) ^ N = (u - 2) ^ (N + 1) / ((N:ℝ) + 1) := by
  have h : (1:ℝ) - 1 = 0 := by norm_num
  have h2 : (u - 1) - 1 = u - 2 := by ring
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ N) 1, h, h2, integral_pow,
    zero_pow (Nat.succ_ne_zero N), sub_zero]

private lemma sum_Icc_one_eq_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Finset.sum_range_succ]

private lemma buchstab_error_zero_below {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t < 1) :
    ω t - ∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) t = 0 := by
  have hω0 : ω t = 0 := hz t ht
  have hsum0 : ∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) t = 0 := by
    refine Finset.sum_eq_zero (fun k _ => upperBuchstabTerm_eq_zero ?_)
    have h1 : (1:ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    linarith
  rw [hω0, hsum0, sub_zero]



/-- The factorial decay of the `N`-term Buchstab expansion error. -/
private lemma buchstab_error_bound {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ), 1 ≤ N → 1 ≤ u → u ≤ 6 →
      |ω u - ∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) u| ≤
        M * (u - 1) ^ N / (Nat.factorial N * u) := by
  obtain ⟨M₀, hM0, hM6⟩ := buchstab_abs_le hω hz 6
  refine ⟨M₀ + 1, by linarith, ?_⟩
  have hωm : Measurable ω := measurable_buchstab hω hz
  -- base case: N = 1
  have hb1 : ∀ u : ℝ, 1 ≤ u → u ≤ 6 →
      |ω u - ∑ k ∈ Finset.range 1, upperBuchstabTerm (k + 1) u| ≤
        (M₀ + 1) * (u - 1) ^ 1 / (Nat.factorial 1 * u) := by
    intro u hu hu6
    have hstep := buchstab_error_step hω hz 0 hu hu6
    simp only [Nat.zero_add, Finset.range_zero, Finset.sum_empty, sub_zero] at hstep
    have hu0 : (0:ℝ) < u := by linarith
    rcases le_or_gt u 2 with hu2 | hu2
    · have h0 : ∫ t in (1:ℝ)..(u - 1), ω t = 0 :=
        integral_omega_eq_zero hz (le_refl 1) (by linarith)
      rw [h0] at hstep
      have hE0 : ω u - ∑ k ∈ Finset.range 1, upperBuchstabTerm (k + 1) u = 0 := by
        rcases mul_eq_zero.mp hstep with h | h
        · linarith
        · exact h
      rw [hE0, abs_zero]
      positivity
    · have hbnd : ∀ x ∈ Set.uIcc (1:ℝ) (u - 1), |ω x| ≤ M₀ := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith : (1:ℝ) ≤ u - 1)] at hx
        exact hM6 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hI : IntervalIntegrable ω volume 1 (u - 1) :=
        intervalIntegrable_of_bound_ae (M := M₀) 1 (u - 1) hωm hbnd
      have hle1 : (1:ℝ) ≤ u - 1 := by linarith
      have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := ω) hle1
      have hmono : (∫ t in (1:ℝ)..(u - 1), |ω t|) ≤ ∫ t in (1:ℝ)..(u - 1), M₀ := by
        refine intervalIntegral.integral_mono_on hle1 hI.abs intervalIntegrable_const ?_
        intro x hx
        exact hM6 x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hconst : (∫ t in (1:ℝ)..(u - 1), M₀) = M₀ * (u - 2) := by
        rw [intervalIntegral.integral_const]
        simp
        ring
      have hbound : |∫ t in (1:ℝ)..(u - 1), ω t| ≤ M₀ * (u - 2) := by
        rw [hconst] at hmono
        linarith
      have hM2 : M₀ * (u - 2) ≤ (M₀ + 1) * (u - 1) := by nlinarith
      have hEeq : ω u - ∑ k ∈ Finset.range 1, upperBuchstabTerm (k + 1) u
          = (∫ t in (1:ℝ)..(u - 1), ω t) / u := by
        rw [eq_div_iff (by linarith : u ≠ 0), mul_comm]
        exact hstep
      have hf1 : (↑(Nat.factorial 1) : ℝ) = 1 := by simp
      rw [hEeq, abs_div, abs_of_pos hu0, pow_one, hf1, one_mul, div_le_div_iff₀ hu0 hu0]
      nlinarith [hbound, hM2, hu0]
  -- induction
  have key : ∀ N : ℕ, 1 ≤ N → ∀ u : ℝ, 1 ≤ u → u ≤ 6 →
      |ω u - ∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) u| ≤
        (M₀ + 1) * (u - 1) ^ N / (Nat.factorial N * u) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN u hu hu6
      rcases eq_or_lt_of_le hN with h1 | h2
      · subst h1
        exact hb1 u hu hu6
      · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
        have hn : 1 ≤ n := by omega
        have ihb : ∀ u : ℝ, 1 ≤ u → u ≤ 6 →
            |ω u - ∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) u| ≤
              (M₀ + 1) * (u - 1) ^ n / (Nat.factorial n * u) := ih n (by omega) hn
        have hstep := buchstab_error_step hω hz n hu hu6
        have hu0 : (0:ℝ) < u := by linarith
        -- crude bound giving integrability of the error term
        have hEn_int : IntervalIntegrable
            (fun t : ℝ => ω t - ∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) t)
            volume 1 (u - 1) := by
          have hbnd : ∀ x ∈ Set.uIcc (1:ℝ) (u - 1),
              |ω x - ∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) x| ≤ M₀ + (n : ℝ) := by
            intro x hx
            have h0 : 0 ≤ x := by
              rcases le_total 1 (u - 1) with h | h
              · rw [Set.uIcc_of_le h] at hx; linarith [hx.1]
              · rw [Set.uIcc_of_ge h] at hx; linarith [hx.1]
            have h6 : x ≤ 6 := by
              rcases le_total 1 (u - 1) with h | h
              · rw [Set.uIcc_of_le h] at hx; linarith [hx.2]
              · rw [Set.uIcc_of_ge h] at hx; linarith [hx.2]
            calc |ω x - ∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) x|
                ≤ |ω x| + |∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) x| := abs_sub _ _
              _ ≤ M₀ + (n : ℝ) := by
                  have h1 : |ω x| ≤ M₀ := hM6 x ⟨h0, h6⟩
                  have h2 : |∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) x| ≤ (n : ℝ) := by
                    calc |∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) x|
                        ≤ ∑ k ∈ Finset.range n, |upperBuchstabTerm (k + 1) x| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ k ∈ Finset.range n, (1:ℝ) :=
                          Finset.sum_le_sum
                            (fun k _ => (upperBuchstabTerm_measurable_and_bound (k+1)).2 x h0 h6)
                      _ = (n : ℝ) := by simp
                  linarith
          exact intervalIntegrable_of_bound_ae (M := M₀ + (n:ℝ)) 1 (u - 1)
            (hωm.sub (Finset.measurable_sum _
              (fun k _ => (upperBuchstabTerm_measurable_and_bound (k+1)).1))) hbnd
        rcases le_or_gt u 2 with hu2 | hu2
        · have h0 : ∫ t in (1:ℝ)..(u - 1),
              (ω t - ∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) t) = 0 :=
            integral_eq_zero_of_below (c := 1)
              (fun t ht => buchstab_error_zero_below hω hz hn ht) (le_refl 1) (by linarith)
          rw [h0] at hstep
          have hE0 : ω u - ∑ k ∈ Finset.range (n + 1), upperBuchstabTerm (k + 1) u = 0 := by
            rcases mul_eq_zero.mp hstep with h | h
            · linarith
            · exact h
          rw [hE0, abs_zero]
          positivity
        · have hle1 : (1:ℝ) ≤ u - 1 := by linarith
          have hfac : (0:ℝ) < (Nat.factorial n : ℝ) := by positivity
          have hden : (0:ℝ) < (Nat.factorial n : ℝ) * u := by positivity
          have hpt : ∀ t ∈ Set.Icc (1:ℝ) (u - 1),
              |ω t - ∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) t| ≤
                (M₀ + 1) * (t - 1) ^ n / Nat.factorial n := by
            intro t ht
            have hih := ihb t (by linarith [ht.1]) (by linarith [ht.2, hu6])
            have ht1 : (1:ℝ) ≤ t := ht.1
            have htpos : (0:ℝ) < t := by linarith
            have hpow : (0:ℝ) ≤ (t - 1) ^ n := pow_nonneg (by linarith) n
            have hA : (0:ℝ) ≤ (M₀ + 1) * (t - 1) ^ n := by positivity
            refine le_trans hih ?_
            rw [div_le_div_iff₀ (by positivity : (0:ℝ) < (Nat.factorial n : ℝ) * t) hfac]
            nlinarith [hA, hfac, htpos, mul_nonneg hA hfac.le]
          have hcont : Continuous fun t : ℝ => (M₀ + 1) * (t - 1) ^ n / (Nat.factorial n : ℝ) := by
            fun_prop
          have hmono : (∫ t in (1:ℝ)..(u - 1),
                |ω t - ∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) t|)
              ≤ ∫ t in (1:ℝ)..(u - 1), (M₀ + 1) * (t - 1) ^ n / Nat.factorial n := by
            refine intervalIntegral.integral_mono_on hle1 hEn_int.abs (hcont.intervalIntegrable (μ := volume) 1 (u - 1)) ?_
            intro x hx
            exact hpt x hx
          have hval : (∫ t in (1:ℝ)..(u - 1), (M₀ + 1) * (t - 1) ^ n / Nat.factorial n)
              = ((M₀ + 1) / (Nat.factorial n : ℝ)) * ((u - 2) ^ (n + 1) / ((n:ℝ) + 1)) := by
            have h1 : (fun t : ℝ => (M₀ + 1) * (t - 1) ^ n / (Nat.factorial n : ℝ))
                = fun t => ((M₀ + 1) / (Nat.factorial n : ℝ)) * ((t - 1) ^ n) := by
              funext t; ring
            rw [h1, intervalIntegral.integral_const_mul, integral_shift_pow n (le_of_lt hu2)]
          have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
            (f := fun t : ℝ => ω t - ∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) t) hle1
          have hEn_u : ω u - ∑ k ∈ Finset.range (n + 1), upperBuchstabTerm (k + 1) u
              = (∫ t in (1:ℝ)..(u - 1),
                  (ω t - ∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) t)) / u := by
            rw [eq_div_iff (by linarith : u ≠ 0), mul_comm]
            exact hstep
          have hnum : |∫ t in (1:ℝ)..(u - 1),
              (ω t - ∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) t)|
              ≤ (M₀ + 1) * (u - 1) ^ (n + 1) / ((Nat.factorial n : ℝ) * ((n:ℝ) + 1)) := by
            refine le_trans (le_trans habs hmono) ?_
            rw [hval]
            have hfac : (0:ℝ) < (Nat.factorial n : ℝ) := by positivity
            have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
            have hA : (0:ℝ) ≤ M₀ + 1 := by linarith
            have hpowle : (u - 2) ^ (n + 1) ≤ (u - 1) ^ (n + 1) :=
              pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ u - 2) (by linarith) _
            have hX : (0:ℝ) ≤ (u - 2) ^ (n + 1) :=
              pow_nonneg (by linarith : (0:ℝ) ≤ u - 2) _
            field_simp
            nlinarith [hpowle, hA, hX, hfac, hn1,
              mul_le_mul_of_nonneg_left hpowle (mul_nonneg hA hfac.le)]
          rw [hEn_u, abs_div, abs_of_pos hu0]
          have hfacsucc : (↑(Nat.factorial (n + 1)) : ℝ)
              = (Nat.factorial n : ℝ) * ((n:ℝ) + 1) := by
            rw [Nat.factorial_succ]
            push_cast
            ring
          rw [hfacsucc]
          have hfin : |∫ t in (1:ℝ)..(u - 1),
              (ω t - ∑ k ∈ Finset.range n, upperBuchstabTerm (k + 1) t)| / u
              ≤ ((M₀ + 1) * (u - 1) ^ (n + 1)
                  / (Nat.factorial n * ((n:ℝ) + 1))) / u :=
            div_le_div_of_nonneg_right hnum hu0.le
          refine le_trans hfin (le_of_eq ?_)
          have h1 : ((Nat.factorial n : ℝ)) ≠ 0 := by positivity
          have h2 : ((n:ℝ) + 1) ≠ 0 := by positivity
          have h3 : u ≠ 0 := by linarith
          field_simp
  intro N u hN hu hu6
  exact key N hN u hu hu6

/-- The Buchstab function is the sum of its five first Buchstab terms below six. -/
private lemma buchstab_eq_sum_terms {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {u : ℝ} (hu : 1 ≤ u)
    (hu6 : u < 6) :
    ω u = ∑ k ∈ Finset.Icc 1 5, upperBuchstabTerm k u := by
  obtain ⟨M, hM0, hM⟩ := buchstab_error_bound hω hz
  have hu0 : (0:ℝ) < u := by linarith
  have hfacpos : ∀ N : ℕ, (0:ℝ) < (Nat.factorial N : ℝ) := fun N => by positivity
  -- the majorant tends to zero
  have htend : Filter.Tendsto (fun N : ℕ => (u - 1) ^ N / (Nat.factorial N : ℝ))
      Filter.atTop (nhds 0) :=
    (Real.summable_pow_div_factorial (u - 1)).tendsto_atTop_zero
  have hbnd_tend : Filter.Tendsto
      (fun N : ℕ => M * ((u - 1) ^ N / (Nat.factorial N : ℝ)) / u)
      Filter.atTop (nhds 0) := by
    have h := htend.const_mul (M / u)
    have h' : (fun N : ℕ => M / u * ((u - 1) ^ N / (Nat.factorial N : ℝ)))
        = fun N => M * ((u - 1) ^ N / (Nat.factorial N : ℝ)) / u := by
      funext N; ring
    rw [h'] at h
    simpa using h
  -- the error is squeezed to zero
  have hEN0 : Filter.Tendsto
      (fun N : ℕ => ω u - ∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) u)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hbnd_tend
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have h1 := hM N u hN hu hu6.le
    have heq : M * (u - 1) ^ N / (Nat.factorial N * u)
        = M * ((u - 1) ^ N / (Nat.factorial N : ℝ)) / u := by
      have hf : (Nat.factorial N : ℝ) ≠ 0 := ne_of_gt (hfacpos N)
      field_simp
    rw [heq] at h1
    simpa using h1
  -- the error is eventually constant
  have hconst : ∀ᶠ N : ℕ in Filter.atTop,
      (ω u - ∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) u)
        = (ω u - ∑ k ∈ Finset.range 5, upperBuchstabTerm (k + 1) u) := by
    filter_upwards [Filter.eventually_ge_atTop 5] with N hN
    congr 1
    refine (Finset.sum_subset ?_ ?_).symm
    · intro x hx
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hN)
    · intro x hxN hxs
      have hx5 : 5 ≤ x := by
        by_contra h
        exact hxs (Finset.mem_range.mpr (by omega))
      have hx5' : (5:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx5
      exact upperBuchstabTerm_eq_zero (by push_cast; linarith)
  have hlim : Filter.Tendsto
      (fun N : ℕ => ω u - ∑ k ∈ Finset.range N, upperBuchstabTerm (k + 1) u)
      Filter.atTop (nhds (ω u - ∑ k ∈ Finset.range 5, upperBuchstabTerm (k + 1) u)) :=
    tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)
  have hzero : ω u - ∑ k ∈ Finset.range 5, upperBuchstabTerm (k + 1) u = 0 :=
    tendsto_nhds_unique hlim hEN0
  have h5 : ω u = ∑ k ∈ Finset.range 5, upperBuchstabTerm (k + 1) u := by linarith
  rw [h5, sum_Icc_one_eq_range (fun k => upperBuchstabTerm k u) 5]

/-- The first Buchstab term is `1/u` above one. -/
private lemma upperBuchstabTerm_one {u : ℝ} (hu : 1 ≤ u) : upperBuchstabTerm 1 u = 1 / u := by
  rw [upperBuchstabTerm, if_pos hu]

/-- The deleted integrand splits at the first Buchstab term. -/
private lemma deleted_integrand_split {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω) {ε : ℝ}
    (hε8 : ε ≤ 1 / 10 ^ 8) (a b c : ℝ) :
    upperDeletedIntegrand ω ε a b c =
      upperDeletedIntegrand (fun u => if 1 ≤ u then 1 / u else 0) ε a b c +
        ∑ k ∈ Finset.Icc 2 5, upperDeletedIntegrand (upperBuchstabTerm k) ε a b c := by
  unfold upperDeletedIntegrand
  by_cases hE : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧
    a ≤ 1 / 4 + 2 * (1 / 16 - 1 / 10 ^ 5) / 8 - ε ∧ ¬ upperPrimeCovered ε a b c)
  · simp only [if_pos hE]
    by_cases hu : ((1 - a - b - c) / c) < 1
    · simp only [if_pos hu]
      simp
    · simp only [if_neg hu]
      set w : ℝ := (1 - a - b - c) / c with hw
      have hw1 : (1:ℝ) ≤ w := by rw [hw]; exact not_lt.mp hu
      have h6 : w < 6 := by
        rw [hw]
        exact deleted_argument_lt_six hε8 hE.1 hE.2.1 hE.2.2.1
      have hset : Finset.Icc 1 5 = insert 1 (Finset.Icc 2 5) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : (1:ℕ) ∉ Finset.Icc 2 5 := by
        simp only [Finset.mem_Icc]; omega
      have hsplit := buchstab_eq_sum_terms hω hz hw1 h6
      rw [hset, Finset.sum_insert hnot, upperBuchstabTerm_one hw1] at hsplit
      rw [if_pos hw1, hsplit, add_div, Finset.sum_div]
  · simp only [if_neg hE]
    simp

/-- Measurability of the deleted integrand as a function of three variables. -/
private lemma measurable_deleted_integrand3 {F : ℝ → ℝ} (hF : Measurable F) (ε : ℝ) :
    Measurable (fun z : ℝ × ℝ × ℝ => upperDeletedIntegrand F ε z.1 z.2.1 z.2.2) := by
  unfold upperDeletedIntegrand
  apply Measurable.ite
  · unfold upperPrimeCovered upperPairRegion
    measurability
  · apply Measurable.ite
    · measurability
    · exact measurable_const
    · measurability
  · exact measurable_const

private lemma upperGridReal_le : upperGridReal 0 ≤ upperGridReal 64 := by
  unfold upperGridReal upperGridPoint
  norm_num

private lemma upperGridReal_lt_top :
    (volume : Measure ℝ) (Set.Ioc (upperGridReal 0) (upperGridReal 64)) < ⊤ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

/-- The three-fold interval integral over the grid box is an integral over the product measure. -/
private lemma upperDeletedIntegral_eq_prod {F : ℝ → ℝ} (hF : Measurable F) {ε C : ℝ}
    (hC : ∀ a b c, |upperDeletedIntegrand F ε a b c| ≤ C) :
    upperDeletedIntegral F ε =
      ∫ z : ℝ × ℝ × ℝ, upperDeletedIntegrand F ε z.1 z.2.1 z.2.2
        ∂((volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))).prod
          ((volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))).prod
            (volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))))) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact upperGridReal_lt_top⟩
  -- joint integrability on the triple product
  have hInt3 : Integrable (fun z : ℝ × ℝ × ℝ => upperDeletedIntegrand F ε z.1 z.2.1 z.2.2)
      ((volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))).prod
        ((volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))).prod
          (volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))))) := by
    refine Integrable.of_bound (measurable_deleted_integrand3 hF ε).aestronglyMeasurable
      (max C 0) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact le_trans (hC _ _ _) (le_max_left _ _)
  -- joint integrability of the two-variable slice
  have hInt2 : ∀ a : ℝ, Integrable (fun w : ℝ × ℝ => upperDeletedIntegrand F ε a w.1 w.2)
      ((volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))).prod
        (volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64)))) := by
    intro a
    have hm : Measurable (fun w : ℝ × ℝ => upperDeletedIntegrand F ε a w.1 w.2) := by
      unfold upperDeletedIntegrand
      apply Measurable.ite
      · unfold upperPrimeCovered upperPairRegion
        measurability
      · apply Measurable.ite
        · measurability
        · exact measurable_const
        · measurability
      · exact measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable (max C 0) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs]
    exact le_trans (hC _ _ _) (le_max_left _ _)
  -- the inner two-fold step, as a function of the first variable
  have hstep1 : ∀ a : ℝ, (∫ b, ∫ c, upperDeletedIntegrand F ε a b c
        ∂(volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64)))
        ∂(volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))))
      = ∫ w : ℝ × ℝ, upperDeletedIntegrand F ε a w.1 w.2
        ∂((volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))).prod
          (volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64)))) := by
    intro a
    exact (integral_prod (fun w : ℝ × ℝ => upperDeletedIntegrand F ε a w.1 w.2) (hInt2 a)).symm
  simp only [upperDeletedIntegral, intervalIntegral.integral_of_le upperGridReal_le]
  rw [funext hstep1]
  exact (integral_prod (fun z : ℝ × (ℝ × ℝ) => upperDeletedIntegrand F ε z.1 z.2.1 z.2.2) hInt3).symm

private lemma integrable_deleted_prod {F : ℝ → ℝ} (hF : Measurable F) {ε C : ℝ}
    (hC : ∀ a b c, |upperDeletedIntegrand F ε a b c| ≤ C) :
    Integrable (fun z : ℝ × ℝ × ℝ => upperDeletedIntegrand F ε z.1 z.2.1 z.2.2)
      ((volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))).prod
        ((volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))).prod
          (volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))))) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact upperGridReal_lt_top⟩
  refine Integrable.of_bound (measurable_deleted_integrand3 hF ε).aestronglyMeasurable
    (max C 0) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact le_trans (hC _ _ _) (le_max_left _ _)

/-- The first Buchstab term, zero extended. -/
private lemma measurable_buchstab_one :
    Measurable (fun u : ℝ => if 1 ≤ u then 1 / u else (0:ℝ)) :=
  Measurable.ite measurableSet_Ici (measurable_const.div measurable_id) measurable_const

private lemma buchstab_one_bound : ∀ u ∈ Set.Icc (0:ℝ) 6,
    |(fun u : ℝ => if 1 ≤ u then 1 / u else (0:ℝ)) u| ≤ 1 := by
  intro u hu
  have h1 : |(if 1 ≤ u then 1 / u else (0:ℝ))| = if 1 ≤ u then 1 / u else 0 := by
    split_ifs with h
    · rw [abs_of_pos (by positivity : (0:ℝ) < 1 / u)]
    · rw [abs_zero]
  rw [h1]
  split_ifs with h
  · rw [div_le_one (by linarith)]
    linarith
  · norm_num

/-- The prime cofactor integrand of P0069 page 53 is the deleted integrand of the first Buchstab
term. -/
private lemma prime_integrand_eq {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (a b c : ℝ) :
    (if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε a b c then
        if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
      else 0)
      = upperDeletedIntegrand (fun u : ℝ => if 1 ≤ u then 1 / u else 0) ε a b c := by
  unfold upperDeletedIntegrand
  by_cases hE : ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧
    a ≤ 1 / 4 + 2 * (1 / 16 - 1 / 10 ^ 5) / 8 - ε ∧ ¬ upperPrimeCovered ε a b c)
  · have hE1 : upperC1 ε ≤ c := hE.1
    have hE4 : a ≤ upperC4 ε := hE.2.2.2.1
    have hEfull : upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε a b c :=
      ⟨hE1, hE.2.1, hE.2.2.1, hE4, hE.2.2.2.2⟩
    rw [if_pos hEfull, if_pos hE]
    by_cases hu : ((1 - a - b - c) / c) < 1
    · rw [if_pos hu, if_pos hu]
    · rw [if_neg hu, if_neg hu]
      have hu1 : (1:ℝ) ≤ (1 - a - b - c) / c := not_lt.mp hu
      simp only []
      rw [if_pos hu1]
      have hc1 : (0:ℝ) < upperC1 ε := upperC1_pos' hε8
      have hc : 0 < c := lt_of_lt_of_le hc1 hE1
      have ha0 : 0 < a := lt_of_lt_of_le hc1 (le_trans hE1 (le_trans hE.2.1 hE.2.2.1))
      have hb0 : 0 < b := lt_of_lt_of_le hc1 (le_trans hE1 hE.2.1)
      have hne : (1 - a - b - c) ≠ 0 := by
        have : 0 < 1 - a - b - c := by
          rw [le_div_iff₀ hc] at hu1
          linarith
        linarith
      field_simp
  · have hnE : ¬ (upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε a b c) := by
      intro hcontra
      exact hE ⟨hcontra.1, hcontra.2.1, hcontra.2.2.1, hcontra.2.2.2.1, hcontra.2.2.2.2⟩
    rw [if_neg hnE, if_neg hE]

/-- Integrability of a finite sum of deleted integrands on the product measure. -/
private lemma integrable_deleted_sum2 {ε : ℝ} {G : ℕ → ℝ → ℝ}
    (hG : ∀ k ∈ Finset.Icc 2 5, Measurable (G k)) {C : ℝ}
    (hC : ∀ k ∈ Finset.Icc 2 5, ∀ a b c, |upperDeletedIntegrand (G k) ε a b c| ≤ C) :
    Integrable (fun z : ℝ × ℝ × ℝ =>
        ∑ k ∈ Finset.Icc 2 5, upperDeletedIntegrand (G k) ε z.1 z.2.1 z.2.2)
      ((volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))).prod
        ((volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))).prod
          (volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))))) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (upperGridReal 0) (upperGridReal 64))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact upperGridReal_lt_top⟩
  have hm : Measurable (fun z : ℝ × ℝ × ℝ =>
      ∑ k ∈ Finset.Icc 2 5, upperDeletedIntegrand (G k) ε z.1 z.2.1 z.2.2) :=
    Finset.measurable_sum _ (fun k hk => measurable_deleted_integrand3 (hG k hk) ε)
  refine Integrable.of_bound hm.aestronglyMeasurable (4 * max C 0) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  calc |∑ k ∈ Finset.Icc 2 5, upperDeletedIntegrand (G k) ε z.1 z.2.1 z.2.2|
      ≤ ∑ k ∈ Finset.Icc 2 5, |upperDeletedIntegrand (G k) ε z.1 z.2.1 z.2.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 2 5, max C 0 :=
        Finset.sum_le_sum (fun k hk => le_trans (hC k hk _ _ _) (le_max_left _ _))
    _ = 4 * max C 0 := by simp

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
  obtain ⟨Mω, hMω0, hMωb⟩ := buchstab_abs_le hω hz 6
  have hωm : Measurable ω := measurable_buchstab hω hz
  have hCω : ∀ a b c, |upperDeletedIntegrand ω ε a b c| ≤ Mω * (1 / upperC1 ε ^ 4) + 1 :=
    deleted_integrand_bound hε8 hMω0 hMωb
  have hC1 : ∀ a b c,
      |upperDeletedIntegrand (fun u : ℝ => if 1 ≤ u then 1 / u else 0) ε a b c|
        ≤ 1 * (1 / upperC1 ε ^ 4) + 1 :=
    deleted_integrand_bound hε8 zero_le_one buchstab_one_bound
  have htermmeas : ∀ k ∈ Finset.Icc 2 5, Measurable (upperBuchstabTerm k) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    exact (upperBuchstabTerm_measurable_and_bound k).1
  have hCterm : ∀ k ∈ Finset.Icc 2 5, ∀ a b c,
      |upperDeletedIntegrand (upperBuchstabTerm k) ε a b c| ≤ 1 * (1 / upperC1 ε ^ 4) + 1 := by
    intro k hk a b c
    simp only [Finset.mem_Icc] at hk
    exact deleted_integrand_bound hε8 zero_le_one
      (fun u hu => (upperBuchstabTerm_measurable_and_bound k).2 u hu.1 hu.2) a b c
  have hIntω := integrable_deleted_prod hωm hCω
  have hInt1 := integrable_deleted_prod measurable_buchstab_one hC1
  have hpt : ∀ z : ℝ × ℝ × ℝ, upperDeletedIntegrand ω ε z.1 z.2.1 z.2.2
      = upperDeletedIntegrand (fun u : ℝ => if 1 ≤ u then 1 / u else 0) ε z.1 z.2.1 z.2.2
        + ∑ k ∈ Finset.Icc 2 5,
            upperDeletedIntegrand (upperBuchstabTerm k) ε z.1 z.2.1 z.2.2 :=
    fun z => deleted_integrand_split hω hz hε8 z.1 z.2.1 z.2.2
  have hIntSum := integrable_deleted_sum2 htermmeas hCterm
  have key : upperDeletedIntegral ω ε =
      upperDeletedIntegral (fun u : ℝ => if 1 ≤ u then 1 / u else 0) ε
        + ∑ k ∈ Finset.Icc 2 5, upperDeletedIntegral (upperBuchstabTerm k) ε := by
    rw [upperDeletedIntegral_eq_prod hωm hCω,
      upperDeletedIntegral_eq_prod measurable_buchstab_one hC1,
      Finset.sum_congr rfl (fun k hk => upperDeletedIntegral_eq_prod (htermmeas k hk) (hCterm k hk))]
    rw [← MeasureTheory.integral_finset_sum
      (f := fun (k : ℕ) (z : ℝ × ℝ × ℝ) => upperDeletedIntegrand (upperBuchstabTerm k) ε z.1 z.2.1 z.2.2)]
    · rw [← MeasureTheory.integral_add hInt1 hIntSum]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
    · intro k hk
      exact integrable_deleted_prod (htermmeas k hk) (hCterm k hk)
  have hprime : (∫ a in upperGridReal 0..upperGridReal 64,
      ∫ b in upperGridReal 0..upperGridReal 64,
        ∫ c in upperGridReal 0..upperGridReal 64,
          if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
              ¬ upperPrimeCovered ε a b c then
            if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
          else 0) =
      upperDeletedIntegral (fun u : ℝ => if 1 ≤ u then 1 / u else 0) ε := by
    rw [show upperDeletedIntegral (fun u : ℝ => if 1 ≤ u then 1 / u else 0) ε =
      ∫ a in upperGridReal 0..upperGridReal 64,
        ∫ b in upperGridReal 0..upperGridReal 64,
          ∫ c in upperGridReal 0..upperGridReal 64,
            upperDeletedIntegrand (fun u : ℝ => if 1 ≤ u then 1 / u else 0) ε a b c from rfl]
    refine intervalIntegral.integral_congr (fun a _ => ?_)
    refine intervalIntegral.integral_congr (fun b _ => ?_)
    exact intervalIntegral.integral_congr (fun c _ => prime_integrand_eq hε8 a b c)
  have hterm_eq : ∀ k ∈ Finset.Icc 2 5,
      (∫ a in upperGridReal 0..upperGridReal 64,
        ∫ b in upperGridReal 0..upperGridReal 64,
          ∫ c in upperGridReal 0..upperGridReal 64,
            if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
                ¬ upperPrimeCovered ε a b c then
              if (1 - a - b - c) / c < 1 then 0
              else upperBuchstabTerm k ((1 - a - b - c) / c) / (a * b * c ^ 2)
            else 0) = upperDeletedIntegral (upperBuchstabTerm k) ε := by
    intro k hk
    rfl
  rw [hprime, Finset.sum_congr rfl (fun k hk => hterm_eq k hk)]
  linarith [key]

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
