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
  -- Route: unweighted prefix ≈ d1 * ∫_Y^t du/log u by four-prime PNT and change of variables,
  -- Abel for the weight log m, divide by log Y, absorb the constant density over log Y by
  -- upper_self_scaled_power_saving. Child split SPLIT_upper_self_scaled_deleted_prime_cofactor
  -- assembles this from prefix_count, but that leaf and its further split remain open; this file
  -- cannot import that child without a circular import.
  intro A hA
  set d1 : ℝ :=
    ∫ a in upperGridReal 0..upperGridReal 64,
      ∫ b in upperGridReal 0..upperGridReal 64,
        ∫ c in upperGridReal 0..upperGridReal 64,
          if upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧
              ¬ upperPrimeCovered ε a b c then
            if (1 - a - b - c) / c < 1 then 0 else 1 / (a * b * c * (1 - a - b - c))
          else 0
  obtain ⟨Cps, hps⟩ := upper_self_scaled_power_saving hε hε8 A hA |d1|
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
  -- Remaining: the centred log-weighted prefix for the prime-cofactor weight equals an error
  -- absorbed by Cps * Y * (log x)^(-A). Missing analytic input: four-prime PNT plus partial
  -- summation and the Jacobian change of variables that identify the unweighted sum with
  -- d1 * ∫_Y^t du/log u at every log power. Mathlib supplies AbelSummation and Chebyshev.theta,
  -- LeanLab.PNTPort.psi_explicit_strong supplies a one-dimensional strong PNT, and the child
  -- leaf upper_self_scaled_deleted_prime_cofactor_prefix_count is still sorry. Not FALSE.
  have _ := hps x hxC
  have _ := hL
  have _ := hY0
  have _ := htl
  have _ := htu
  have _ := hlx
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

end LeanLab.BHP1997.Upper312Route
