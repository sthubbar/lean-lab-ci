/-
Job P21v2, piece 4 of 5. A split of
`DecompC165d.upper_slack_window_of_profile` into small named leaves.
P0069 Baker Harman Pintz 1997, pages 43 to 53, Lemmas 29, 33 and 34,
displays 5.18 to 5.23 and display 1.9.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_UpperShortC165Leaves_upper_normalized_raw_conditions_slack

namespace LeanLab.FX.P21.UpperSlackWindow

open Classical Complex
open LeanLab.BHP1997 LeanLab.BHP1997.Decomp132 LeanLab.BHP1997.DecompC165b
open LeanLab.BHP1997.DecompC165d
open scoped BigOperators

set_option maxHeartbeats 1000000

/-! ### Elementary leaves -/

/-- LEAF: elementary. A finite sum of reals is at most `N` times a nonnegative
uniform upper bound, when the cardinality of the index set is at most `N`. -/
theorem leaf_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) (M N : ℝ)
    (hf : ∀ i ∈ s, f i ≤ M) (hM : 0 ≤ M) (hcard : (s.card : ℝ) ≤ N) :
    ∑ i ∈ s, f i ≤ N * M := by
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, M := Finset.sum_le_sum hf
    _ = s.card * M := by simp
    _ ≤ N * M := mul_le_mul_of_nonneg_right hcard hM

/-- LEAF: elementary. The number of Dirichlet characters to the modulus `q` is at
most `q`. -/
theorem leaf_card_characters_le (q : ℕ) (hq : 1 ≤ q) :
    ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) ≤ (q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have h : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.card (DirichletCharacter ℂ q) := by
    rw [Nat.card_eq_fintype_card, Fintype.card]
  have h2 : Nat.card (DirichletCharacter ℂ q) = Nat.totient q := by
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [h, h2]
  exact_mod_cast Nat.totient_le q

/-- LEAF: elementary. Multiplying a quotient by a positive modulus returns the
numerator. -/
theorem leaf_cancel_modulus (K : ℝ) (q : ℕ) (hq : 1 ≤ q) : (q : ℝ) * (K / q) = K := by
  have : (q : ℝ) ≠ 0 := by positivity
  field_simp

/-- LEAF: elementary. The condition iv envelope is nonnegative once `x` is at least
one and the constant is nonnegative. -/
theorem leaf_envelope_nonneg (C : ℝ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) (x : ℝ) (hx : 1 ≤ x)
    (q : ℕ) (A : ℝ) :
    0 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  have h1 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have h2 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx) _
  exact mul_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg _)) h1) h2

/-! ### The analytic leaf -/

/-- LEAF: analytic core, finer than the parent. P0069 pages 43 to 53. For one
Dirichlet character, the moving window of the recentered normalized upper weight has
mean square at most the display 1.9 envelope divided by the modulus. Summing over the
at most `q` characters then stays inside the envelope.
CONDITIONAL on Theorem 4 and Lemma 9, and on the main term premise `hmain`. -/
theorem leaf_single_character_window
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hmain : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x → ∀ χ : DirichletCharacter ℂ q,
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          (∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 *
              x ^ (11 / 20 + ε) * Real.log x ^ (-A) / q := by
  sorry

/-! ### Assembly, no sorry of its own -/

/-- The parent step `DecompC165d.upper_slack_window_of_profile`, assembled from the
leaves above with the empty exceptional set.
CONDITIONAL on the open leaves above. -/
theorem upper_slack_window_of_profile
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hmain : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D x m)) := by
  refine ⟨fun _ _ _ => ∅, ?_⟩
  intro A hA
  obtain ⟨C, hC0, hC⟩ :=
    leaf_single_character_window h4 h9 hε hε8 v hc hD hLip hmain A hA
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
            ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) ≤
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
          ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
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
example : type_of% LeanLab.BHP1997.DecompC165d.upper_slack_window_of_profile :=
  @upper_slack_window_of_profile

end LeanLab.FX.P21.UpperSlackWindow
