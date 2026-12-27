/-
Split of `leaf_prime_sample_principal` in
`LeanLab.BHP1997.SPLIT_leaf_retained_regions_and_samples`.
The estimate is cut along the sign of the height parameter, the lower and
upper height band, and the lower and upper half of the dyadic index window.
Each of the eight leaves is a single bound on a strictly smaller sign case,
height band and index window, and the assembly adds the eight bounds using
finite sum splitting and the triangle inequality, with no remaining open step.
-/
import LeanLab.BHP1997.SPLIT_leaf_retained_regions_and_samples

namespace LeanLab.BHP1997.LowerSupply795.Recut888

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open scoped BigOperators

open private referenceIndices heightNorm lossBudget
  from LeanLab.BHP1997.Recut888_SPLIT_Decomp312a_lower_mean_value_supply

/-- LEAF: Step 1 of 8, the positive height sign on the lower height band for
the lower half of the dyadic index window. For heights between
`exp((log x)^(1/3))` and `x^(1/4)`, the sum over a well spaced set of the
norms of the character-twisted tapered prime sum over `(x/2, x]` is at most
`C * x^(1/2) * (log x)^(-A)` once `x` is large, for principal characters
of modulus at most `(log x)^A`. -/
theorem leaf_prime_sample_principal_pos_low_first
    (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε) (hεη : ε < 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (1 / 4 : ℝ)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
            (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
              χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 2 of 8, the positive height sign on the lower height band for
the upper half of the dyadic index window. For heights between
`exp((log x)^(1/3))` and `x^(1/4)`, the sum over a well spaced set of the
norms of the character-twisted tapered prime sum over `(x, 2x]` is at most
`C * x^(1/2) * (log x)^(-A)` once `x` is large, for principal characters
of modulus at most `(log x)^A`. -/
theorem leaf_prime_sample_principal_pos_low_second
    (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε) (hεη : ε < 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (1 / 4 : ℝ)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
              χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 3 of 8, the positive height sign on the upper height band for
the lower half of the dyadic index window. For heights between `x^(1/4)` and
`x^(0.45 - 2 * ε / 3)`, the sum over a well spaced set of the norms of the
character-twisted tapered prime sum over `(x/2, x]` is at most
`C * x^(1/2) * (log x)^(-A)` once `x` is large, for principal characters
of modulus at most `(log x)^A`. -/
theorem leaf_prime_sample_principal_pos_high_first
    (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε) (hεη : ε < 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
            (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
              χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨ε₀, hε₀, hthm⟩ := h4 1
  have hcut : ∀ x : ℝ, 0 < x → Decomp528a.taper x x = 1 :=
    fun x hx => Decomp528a.taper_one hx (by linarith) (by linarith)
  sorry

/-- LEAF: Step 4 of 8, the positive height sign on the upper height band for
the upper half of the dyadic index window. For heights between `x^(1/4)` and
`x^(0.45 - 2 * ε / 3)`, the sum over a well spaced set of the norms of the
character-twisted tapered prime sum over `(x, 2x]` is at most
`C * x^(1/2) * (log x)^(-A)` once `x` is large, for principal characters
of modulus at most `(log x)^A`. -/
theorem leaf_prime_sample_principal_pos_high_second
    (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε) (hεη : ε < 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
              χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨ε₀, hε₀, hthm⟩ := h4 1
  have hcut : ∀ x : ℝ, 0 < x → Decomp528a.taper x x = 1 :=
    fun x hx => Decomp528a.taper_one hx (by linarith) (by linarith)
  sorry

/-- LEAF: Step 5 of 8, the negative height sign on the lower height band for
the lower half of the dyadic index window. For heights between
`exp((log x)^(1/3))` and `x^(1/4)`, the sum over a well spaced set of the
norms of the character-twisted tapered prime sum over `(x/2, x]` at negative
height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large, for
principal characters of modulus at most `(log x)^A`. -/
theorem leaf_prime_sample_principal_neg_low_first
    (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε) (hεη : ε < 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (1 / 4 : ℝ)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
            (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
              χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 6 of 8, the negative height sign on the lower height band for
the upper half of the dyadic index window. For heights between
`exp((log x)^(1/3))` and `x^(1/4)`, the sum over a well spaced set of the
norms of the character-twisted tapered prime sum over `(x, 2x]` at negative
height is at most `C * x^(1/2) * (log x)^(-A)` once `x` is large, for
principal characters of modulus at most `(log x)^A`. -/
theorem leaf_prime_sample_principal_neg_low_second
    (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε) (hεη : ε < 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (1 / 4 : ℝ)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
              χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 7 of 8, the negative height sign on the upper height band for
the lower half of the dyadic index window. For heights between `x^(1/4)` and
`x^(0.45 - 2 * ε / 3)`, the sum over a well spaced set of the norms of the
character-twisted tapered prime sum over `(x/2, x]` at negative height is at
most `C * x^(1/2) * (log x)^(-A)` once `x` is large, for principal
characters of modulus at most `(log x)^A`. -/
theorem leaf_prime_sample_principal_neg_high_first
    (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε) (hεη : ε < 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
            (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
              χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X₁, hCX⟩ := leaf_prime_sample_principal_pos_high_first h4 hε hεη A hA
  refine ⟨C, X₁, ?_⟩
  intro x hx q hq hqx χ hχ S hS hsep
  have hnorm : ∀ t : ℝ,
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ =
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖ := by
    intro t
    rw [← Complex.norm_conj]
    congr 1
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkarg : ((k : ℂ)).arg ≠ Real.pi := by
      rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast,
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg k)]
      exact Real.pi_pos.ne
    have hcpow : (starRingEnd ℂ) ((k : ℂ) ^ Thm4.half (-t)) =
        (k : ℂ) ^ Thm4.half t := by
      have h1 := Complex.conj_cpow (k : ℂ) (Thm4.half t) hkarg
      rw [map_natCast] at h1
      have h2 : (starRingEnd ℂ) (Thm4.half t) = Thm4.half (-t) := by
        simp [Thm4.half, map_ofNat]
      rw [h2] at h1
      exact h1.symm
    rw [map_div₀, map_mul, Complex.conj_ofReal, hcpow]
    congr 2
    rw [hχ]
    by_cases hu : IsUnit (k : ZMod q)
    · rw [MulChar.one_apply hu, map_one]
    · rw [MulChar.map_nonunit _ hu, map_zero]
  have hcongr : (∑ t ∈ S,
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) =
      (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) :=
    Finset.sum_congr rfl (fun t _ => hnorm t)
  rw [hcongr]
  exact hCX x hx q hq hqx χ hχ S hS hsep

/-- LEAF: Step 8 of 8, CONDITIONAL on leaf_prime_sample_principal_pos_high_second
and on Thm4.Theorem4Paper, the negative height sign on the upper height band for
the upper half of the dyadic index window. For heights between `x^(1/4)` and
`x^(0.45 - 2 * ε / 3)`, the sum over a well spaced set of the norms of the
character-twisted tapered prime sum over `(x, 2x]` at negative height is at
most `C * x^(1/2) * (log x)^(-A)` once `x` is large, for principal
characters of modulus at most `(log x)^A`. -/
theorem leaf_prime_sample_principal_neg_high_second
    (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε) (hεη : ε < 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ S : Finset ℝ,
        (∀ t ∈ S, x ^ (1 / 4 : ℝ) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
              χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X₁, hCX⟩ := leaf_prime_sample_principal_pos_high_second h4 hε hεη A hA
  refine ⟨C, X₁, ?_⟩
  intro x hx q hq hqx χ hχ S hS hsep
  have hnorm : ∀ t : ℝ,
      ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖ =
      ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖ := by
    intro t
    rw [← Complex.norm_conj]
    congr 1
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkarg : ((k : ℂ)).arg ≠ Real.pi := by
      rw [show (k : ℂ) = ((k : ℝ) : ℂ) by norm_cast,
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg k)]
      exact Real.pi_pos.ne
    have hcpow : (starRingEnd ℂ) ((k : ℂ) ^ Thm4.half (-t)) =
        (k : ℂ) ^ Thm4.half t := by
      have h1 := Complex.conj_cpow (k : ℂ) (Thm4.half t) hkarg
      rw [map_natCast] at h1
      have h2 : (starRingEnd ℂ) (Thm4.half t) = Thm4.half (-t) := by
        simp [Thm4.half, map_ofNat]
      rw [h2] at h1
      exact h1.symm
    rw [map_div₀, map_mul, Complex.conj_ofReal, hcpow]
    congr 2
    rw [hχ]
    by_cases hu : IsUnit (k : ZMod q)
    · rw [MulChar.one_apply hu, map_one]
    · rw [MulChar.map_nonunit _ hu, map_zero]
  have hcongr : (∑ t ∈ S,
      ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)‖) =
      (∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t‖) :=
    Finset.sum_congr rfl (fun t _ => hnorm t)
  rw [hcongr]
  exact hCX x hx q hq hqx χ hχ S hS hsep

/-- Splitting a sum over an index interval `Ioc a c` at an intermediate
natural number `b`. -/
private lemma sum_Ioc_split_at (f : ℕ → ℂ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ k ∈ Finset.Ioc a c, f k) =
      (∑ k ∈ Finset.Ioc a b, f k) + (∑ k ∈ Finset.Ioc b c, f k) := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc,
    Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]

/-- The norm of the full dyadic sum is at most the sum of the norms of the
two half-window sums. -/
private lemma heightNorm_le_half_norms (a : ℝ → ℕ → ℝ) (x σ : ℝ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ)
    (h1 : ⌊x / 2⌋₊ ≤ ⌊x⌋₊) (h2 : ⌊x⌋₊ ≤ ⌊2 * x⌋₊) :
    heightNorm a x σ χ t ≤
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (a x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)‖ +
      ‖∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (a x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)‖ := by
  unfold heightNorm
  rw [sum_Ioc_split_at
    (f := fun k => (a x k : ℂ) * χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (σ * t)) h1 h2]
  exact norm_add_le _ _

/-- Assembly of `leaf_prime_sample_principal` from the eight leaves.
A well spaced set is split at `x^(1/4)`, the dyadic index window is split at
`⌊x⌋₊`, the corresponding leaf bounds each of the eight cases and the eight
constants are added. -/
theorem leaf_prime_sample_principal_split (h4 : Thm4.Theorem4Paper) {ε : ℝ}
    (hε : 0 < ε) (hεη : ε < 1 / 10) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      χ = 1 → ∀ σ ∈ ({-1, 1} : Finset ℝ), ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        (∑ t ∈ S,
          heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
            x σ χ t) ≤
          C * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, X1, h1⟩ := leaf_prime_sample_principal_pos_low_first h4 hε hεη A hA
  obtain ⟨C2, X2, h2⟩ := leaf_prime_sample_principal_pos_low_second h4 hε hεη A hA
  obtain ⟨C3, X3, h3⟩ := leaf_prime_sample_principal_pos_high_first h4 hε hεη A hA
  obtain ⟨C4, X4, h4b⟩ := leaf_prime_sample_principal_pos_high_second h4 hε hεη A hA
  obtain ⟨C5, X5, h5⟩ := leaf_prime_sample_principal_neg_low_first h4 hε hεη A hA
  obtain ⟨C6, X6, h6⟩ := leaf_prime_sample_principal_neg_low_second h4 hε hεη A hA
  obtain ⟨C7, X7, h7⟩ := leaf_prime_sample_principal_neg_high_first h4 hε hεη A hA
  obtain ⟨C8, X8, h8⟩ := leaf_prime_sample_principal_neg_high_second h4 hε hεη A hA
  refine ⟨max (C1 + C2 + C3 + C4) (C5 + C6 + C7 + C8),
    max (max (max (max (max (max (max (max X1 X2) X3) X4) X5) X6) X7) X8) 1, ?_⟩
  intro x hx q hq hqx χ hχ σ hσ S hS hsep
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX1, hX2⟩, hX3⟩, hX4⟩, hX5⟩, hX6⟩, hX7⟩, hX8⟩, hx1⟩ := hx
  have hfloor1 : ⌊x / 2⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hfloor2 : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
  have hF : 0 ≤ x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  let Slo : Finset ℝ := S.filter (fun t : ℝ => t ≤ x ^ (1 / 4 : ℝ))
  let Shi : Finset ℝ := S.filter (fun t : ℝ => ¬ t ≤ x ^ (1 / 4 : ℝ))
  have hSlo_range : ∀ t ∈ Slo, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
      t ≤ x ^ (1 / 4 : ℝ) := by
    intro t ht
    exact ⟨(hS t (Finset.mem_filter.mp ht).1).1, (Finset.mem_filter.mp ht).2⟩
  have hShi_range : ∀ t ∈ Shi, x ^ (1 / 4 : ℝ) ≤ t ∧
      t ≤ x ^ (0.45 - 2 * ε / 3) := by
    intro t ht
    obtain ⟨htS, hnot⟩ := Finset.mem_filter.mp ht
    exact ⟨le_of_lt (not_le.mp hnot), (hS t htS).2⟩
  have hSlo_sep : ∀ s ∈ Slo, ∀ t ∈ Slo, s ≠ t → 1 ≤ |s - t| :=
    fun s hs t ht hne =>
      hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hne
  have hShi_sep : ∀ s ∈ Shi, ∀ t ∈ Shi, s ≠ t → 1 ≤ |s - t| :=
    fun s hs t ht hne =>
      hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hne
  have hSepS : ∀ f : ℝ → ℝ,
      (∑ t ∈ S, f t) = (∑ t ∈ Slo, f t) + (∑ t ∈ Shi, f t) := by
    intro f
    exact (Finset.sum_filter_add_sum_filter_not S
      (fun t : ℝ => t ≤ x ^ (1 / 4 : ℝ)) f).symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  rcases hσ with rfl | rfl
  · let N1 : ℝ → ℂ := fun t =>
      ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)
    let N2 : ℝ → ℂ := fun t =>
      ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half (-t)
    have hhn : ∀ t : ℝ,
        heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
          x (-1) χ t ≤ ‖N1 t‖ + ‖N2 t‖ := by
      intro t
      have hneg : (-1 : ℝ) * t = -t := by ring
      have h := heightNorm_le_half_norms
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k)) x (-1) χ t hfloor1 hfloor2
      simpa only [hneg] using h
    have hsum_pair : ∀ T : Finset ℝ,
        (∑ t ∈ T,
          heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
            x (-1) χ t) ≤
          (∑ t ∈ T, ‖N1 t‖) + (∑ t ∈ T, ‖N2 t‖) := by
      intro T
      calc
        (∑ t ∈ T,
          heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
            x (-1) χ t)
            ≤ ∑ t ∈ T, (‖N1 t‖ + ‖N2 t‖) :=
              Finset.sum_le_sum (fun t _ => hhn t)
        _ = (∑ t ∈ T, ‖N1 t‖) + (∑ t ∈ T, ‖N2 t‖) := Finset.sum_add_distrib
    have b1 := h5 x hX5 q hq hqx χ hχ Slo hSlo_range hSlo_sep
    have b2 := h6 x hX6 q hq hqx χ hχ Slo hSlo_range hSlo_sep
    have b3 := h7 x hX7 q hq hqx χ hχ Shi hShi_range hShi_sep
    have b4 := h8 x hX8 q hq hqx χ hχ Shi hShi_range hShi_sep
    have b1' : (∑ t ∈ Slo, ‖N1 t‖) ≤
        C5 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
      have hb : (∑ t ∈ Slo, ‖N1 t‖) ≤
          C5 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := b1
      simpa only [mul_assoc] using hb
    have b2' : (∑ t ∈ Slo, ‖N2 t‖) ≤
        C6 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
      have hb : (∑ t ∈ Slo, ‖N2 t‖) ≤
          C6 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := b2
      simpa only [mul_assoc] using hb
    have b3' : (∑ t ∈ Shi, ‖N1 t‖) ≤
        C7 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
      have hb : (∑ t ∈ Shi, ‖N1 t‖) ≤
          C7 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := b3
      simpa only [mul_assoc] using hb
    have b4' : (∑ t ∈ Shi, ‖N2 t‖) ≤
        C8 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
      have hb : (∑ t ∈ Shi, ‖N2 t‖) ≤
          C8 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := b4
      simpa only [mul_assoc] using hb
    have hsig : (∑ t ∈ S,
        heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
          x (-1) χ t) ≤
        (C5 + C6 + C7 + C8) * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
      rw [hSepS (fun t =>
        heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
          x (-1) χ t)]
      calc
        (∑ t ∈ Slo,
          heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
            x (-1) χ t) +
        (∑ t ∈ Shi,
          heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
            x (-1) χ t)
            ≤ ((∑ t ∈ Slo, ‖N1 t‖) + (∑ t ∈ Slo, ‖N2 t‖)) +
              ((∑ t ∈ Shi, ‖N1 t‖) + (∑ t ∈ Shi, ‖N2 t‖)) :=
              add_le_add (hsum_pair Slo) (hsum_pair Shi)
        _ ≤ (C5 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) +
              C6 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A))) +
            (C7 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) +
              C8 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A))) :=
              add_le_add (add_le_add b1' b2') (add_le_add b3' b4')
        _ = (C5 + C6 + C7 + C8) * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by ring
    calc
      (∑ t ∈ S,
        heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
          x (-1) χ t)
          ≤ (C5 + C6 + C7 + C8) * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := hsig
      _ ≤ max (C1 + C2 + C3 + C4) (C5 + C6 + C7 + C8) *
            (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hF
      _ = (max (C1 + C2 + C3 + C4) (C5 + C6 + C7 + C8) * x ^ (1 / 2 : ℝ)) *
            Real.log x ^ (-A) := by ring
  · let N1 : ℝ → ℂ := fun t =>
      ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t
    let N2 : ℝ → ℂ := fun t =>
      ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k) x k : ℂ) *
          χ (k : ZMod q) / (k : ℂ) ^ Thm4.half t
    have hhn : ∀ t : ℝ,
        heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
          x 1 χ t ≤ ‖N1 t‖ + ‖N2 t‖ := by
      intro t
      have hpos : (1 : ℝ) * t = t := by ring
      have h := heightNorm_le_half_norms
        (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k)) x 1 χ t hfloor1 hfloor2
      simpa only [hpos] using h
    have hsum_pair : ∀ T : Finset ℝ,
        (∑ t ∈ T,
          heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
            x 1 χ t) ≤
          (∑ t ∈ T, ‖N1 t‖) + (∑ t ∈ T, ‖N2 t‖) := by
      intro T
      calc
        (∑ t ∈ T,
          heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
            x 1 χ t)
            ≤ ∑ t ∈ T, (‖N1 t‖ + ‖N2 t‖) :=
              Finset.sum_le_sum (fun t _ => hhn t)
        _ = (∑ t ∈ T, ‖N1 t‖) + (∑ t ∈ T, ‖N2 t‖) := Finset.sum_add_distrib
    have b1 := h1 x hX1 q hq hqx χ hχ Slo hSlo_range hSlo_sep
    have b2 := h2 x hX2 q hq hqx χ hχ Slo hSlo_range hSlo_sep
    have b3 := h3 x hX3 q hq hqx χ hχ Shi hShi_range hShi_sep
    have b4 := h4b x hX4 q hq hqx χ hχ Shi hShi_range hShi_sep
    have b1' : (∑ t ∈ Slo, ‖N1 t‖) ≤
        C1 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
      have hb : (∑ t ∈ Slo, ‖N1 t‖) ≤
          C1 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := b1
      simpa only [mul_assoc] using hb
    have b2' : (∑ t ∈ Slo, ‖N2 t‖) ≤
        C2 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
      have hb : (∑ t ∈ Slo, ‖N2 t‖) ≤
          C2 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := b2
      simpa only [mul_assoc] using hb
    have b3' : (∑ t ∈ Shi, ‖N1 t‖) ≤
        C3 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
      have hb : (∑ t ∈ Shi, ‖N1 t‖) ≤
          C3 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := b3
      simpa only [mul_assoc] using hb
    have b4' : (∑ t ∈ Shi, ‖N2 t‖) ≤
        C4 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
      have hb : (∑ t ∈ Shi, ‖N2 t‖) ≤
          C4 * x ^ (1 / 2 : ℝ) * Real.log x ^ (-A) := b4
      simpa only [mul_assoc] using hb
    have hsig : (∑ t ∈ S,
        heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
          x 1 χ t) ≤
        (C1 + C2 + C3 + C4) * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by
      rw [hSepS (fun t =>
        heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
          x 1 χ t)]
      calc
        (∑ t ∈ Slo,
          heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
            x 1 χ t) +
        (∑ t ∈ Shi,
          heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
            x 1 χ t)
            ≤ ((∑ t ∈ Slo, ‖N1 t‖) + (∑ t ∈ Slo, ‖N2 t‖)) +
              ((∑ t ∈ Shi, ‖N1 t‖) + (∑ t ∈ Shi, ‖N2 t‖)) :=
              add_le_add (hsum_pair Slo) (hsum_pair Shi)
        _ ≤ (C1 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) +
              C2 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A))) +
            (C3 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) +
              C4 * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A))) :=
              add_le_add (add_le_add b1' b2') (add_le_add b3' b4')
        _ = (C1 + C2 + C3 + C4) * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := by ring
    calc
      (∑ t ∈ S,
        heightNorm (Decomp528a.tapered (fun _ k => Decomp132.primeWeight k))
          x 1 χ t)
          ≤ (C1 + C2 + C3 + C4) * (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) := hsig
      _ ≤ max (C1 + C2 + C3 + C4) (C5 + C6 + C7 + C8) *
            (x ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hF
      _ = (max (C1 + C2 + C3 + C4) (C5 + C6 + C7 + C8) * x ^ (1 / 2 : ℝ)) *
            Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.LowerSupply795.Recut888
