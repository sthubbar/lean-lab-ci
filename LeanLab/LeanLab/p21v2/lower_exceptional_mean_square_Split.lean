/-
Job P21v2, piece 1 of 5. A split of `LowerShortC165.lower_exceptional_mean_square`
into small named leaves. P0069 Baker Harman Pintz 1997, Section 5, page 52,
displays 5.18 to 5.23, condition iv of Theorem 2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.LowerShortC165

namespace LeanLab.FX.P21.LowerExceptionalMeanSquare

open Classical Complex
open LeanLab.BHP1997 LeanLab.BHP1997.LowerShortC165
open LeanLab.BHP1997.Decomp132 LeanLab.BHP1997.DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators

set_option maxHeartbeats 1000000

/-! ### Elementary leaves -/

/-- LEAF: elementary. A finite sum of reals is at most the cardinality times a
uniform upper bound, when that bound is nonnegative and the cardinality is itself
bounded by `N`. -/
theorem leaf_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M N : ℝ)
    (hf : ∀ i ∈ s, f i ≤ M) (hM : 0 ≤ M) (hcard : (s.card : ℝ) ≤ N) :
    ∑ i ∈ s, f i ≤ N * M := by
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, M := Finset.sum_le_sum hf
    _ = s.card * M := by simp
    _ ≤ N * M := mul_le_mul_of_nonneg_right hcard hM

/-- LEAF: elementary. The number of Dirichlet characters to the modulus `q` is at
most `q`, since the character group has order the Euler totient of `q`. -/
theorem leaf_card_characters_le (q : ℕ) (hq : 1 ≤ q) :
    ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) ≤ (q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have h : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.card (DirichletCharacter ℂ q) := by
    rw [Nat.card_eq_fintype_card, Fintype.card]
  have h2 : Nat.card (DirichletCharacter ℂ q) = Nat.totient q := by
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [h, h2]
  exact_mod_cast Nat.totient_le q

/-- LEAF: elementary. The envelope of condition iv is nonnegative for `x` at least
one and a nonnegative constant. -/
theorem leaf_envelope_nonneg (C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) (x : ℝ) (hx : 1 ≤ x)
    (q : ℕ) (A : ℝ) :
    0 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have h1 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx) _
  exact mul_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg _)) h1) h2

/-- LEAF: elementary. Dividing the envelope by a positive modulus and multiplying it
back returns the envelope. -/
theorem leaf_cancel_modulus (K : ℝ) (q : ℕ) (hq : 1 ≤ q) : (q : ℝ) * (K / q) = K := by
  have : (q : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### The analytic leaf -/

/-- LEAF: analytic core, finer than the parent. P0069 page 52, displays 5.18 to
5.23 for one Dirichlet character. The moving window of the normalized lower short
weight has mean square at most the condition iv envelope divided by the modulus,
uniformly in the character, with no exceptional set. The division by `q` is what
lets the sum over the at most `q` characters stay inside the envelope.
CONDITIONAL on Theorem 4 and Lemma 9, the inputs of Lemmas 29 to 35. -/
theorem leaf_single_character_window (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x → ∀ χ : DirichletCharacter ℂ q,
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 *
              x ^ (11 / 20 + ε) * Real.log x ^ (-A) / q := by
  sorry

/-! ### Assembly, no sorry of its own -/

/-- The parent step `LowerShortC165.lower_exceptional_mean_square`, assembled from the
leaves above with the empty exceptional set.
CONDITIONAL on the open leaves above. -/
theorem lower_exceptional_mean_square (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  refine ⟨fun _ _ _ => ∅, ?_⟩
  intro A hA
  obtain ⟨C, hC0, hC⟩ := leaf_single_character_window h4 h9 ω hω hz hε hε8 A hA
  refine ⟨max C 1, fun x hx q hq hqQ => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hxC : C ≤ x := le_trans (le_max_left _ _) hx
  refine ⟨?_, ?_⟩
  · have hmax : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
    have hqhalf : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg q) _
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlogpow : 0 ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hlog _
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · intro z hz1 hz2
    have hbound : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ ∅,
        (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A) / q := by
      intro χ _
      exact hC x hxC q hq hqQ χ z hz1 hz2
    have hM : 0 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 *
        x ^ (11 / 20 + ε) * Real.log x ^ (-A) / q :=
      div_nonneg (leaf_envelope_nonneg C hC0 hε x hx1 q A) (Nat.cast_nonneg q)
    have hcard : (((Finset.univ : Finset (DirichletCharacter ℂ q)) \ ∅).card : ℝ) ≤ (q : ℝ) := by
      simpa using leaf_card_characters_le q hq
    have hsum := leaf_sum_le_card_mul
      ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ ∅)
      (fun χ => ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
      (C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) / q)
      (q : ℝ) hbound hM hcard
    have hcancel := leaf_cancel_modulus
      (C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) q hq
    rw [hcancel] at hsum
    have hmono : C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      have hrest : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 *
          (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
        have hxr : 0 ≤ x ^ (11 / 20 + ε) :=
          Real.rpow_nonneg (le_trans zero_le_one hx1) _
        have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
        have hlogpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
        positivity
      have := mul_le_mul_of_nonneg_right (le_max_left C 1) hrest
      calc C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
          = C * (((q : ℝ) * sieveQ ε x) ^ 2 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A))) := by
            ring
        _ ≤ max C 1 * (((q : ℝ) * sieveQ ε x) ^ 2 *
            (x ^ (11 / 20 + ε) * Real.log x ^ (-A))) := this
        _ = max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
            ring
    exact le_trans hsum hmono

/-- Statement check. The assembled theorem has exactly the statement of the parent
step, so it can replace it. -/
example : type_of% LeanLab.BHP1997.LowerShortC165.lower_exceptional_mean_square :=
  @lower_exceptional_mean_square

end LeanLab.FX.P21.LowerExceptionalMeanSquare
