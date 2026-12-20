/-
Split of `leaf_exceptional_cardinality` in `LeanLab.BHP1997.DecompF9223` into
three leaves: production of the exceptional family with its cardinality bound,
and the averaged squared character-sum estimate on the complement of that family
in the two halves of the shift range. The assembly result
`leaf_exceptional_cardinality_split` has the same statement as the target and is
derived from the three leaves with no unproved step of its own.
-/
import LeanLab.BHP1997.DecompF9223

namespace LeanLab.BHP1997.LowerShortC165
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators
set_option maxHeartbeats 400000

/-- LEAF: Step 1 of 3. Produce the exceptional family of characters together with
its cardinality bound. For every level A there is a family E(A, x, q) of characters
whose cardinality is at most C * q ^ (1/2) * (log x) ^ (-2 * A), uniformly for x
past a threshold and for every modulus q at most sieveQ ε x. This is the
cardinality conjunct of the target statement with the mean-square conjunct
dropped. -/
theorem leaf_exceptional_cardinality_small_set
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  refine ⟨fun _ _ _ => ∅, fun A hA => ⟨1, ?_⟩⟩
  intro x hx q hq hqQ
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg q) _
  have hl0 : (0 : ℝ) ≤ Real.log x ^ (-2 * A) :=
    Real.rpow_nonneg (Real.log_nonneg hx1) _
  simp only [Finset.card_empty, Nat.cast_zero, one_mul]
  exact mul_nonneg hq0 hl0

/-- Dropping characters from a finite sum of nonnegative real terms can only
decrease the sum. This is the elementary reduction of the two mean-square
leaves to the full character sum over `Finset.univ`, i.e. the case `E = ∅`. -/
private theorem sum_compl_le_sum_univ {α : Type} [DecidableEq α] [Fintype α]
    (E : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ (Finset.univ : Finset α) \ E, f a ≤
      ∑ a ∈ (Finset.univ : Finset α), f a := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro a ha
    simp only [Finset.mem_sdiff] at ha
    exact ha.1
  · intro a _ _
    exact hf a

/-- The lower-half mean-square leaf follows from the full-character estimate
(the case `E A x q = ∅` of the exceptional family). The cardinality hypothesis
is not needed for this direction. -/
private theorem leaf_mean_square_lower_of_univ
    (ω : ℝ → ℝ) {ε : ℝ}
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hfull : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := hfull A hA
  refine ⟨max C 1, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right C 1) hx
  have hxC : C ≤ x := le_trans (le_max_left C 1) hx
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by
    have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) :=
      Real.rpow_nonneg (by linarith) _
    linarith
  have hle := sum_compl_le_sum_univ (E A x q)
    (fun χ : DirichletCharacter ℂ q =>
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
    (fun χ => intervalIntegral.integral_nonneg hab (fun y _ => by positivity))
  have hR0 : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
      Real.log x ^ (-A) := by
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hQ0 : (0 : ℝ) ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
    have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _
    have hl0 : (0 : ℝ) ≤ Real.log x ^ (-A) :=
      Real.rpow_nonneg (Real.log_nonneg hx1) _
    positivity
  have hmain : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
      ≤ max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A) := by
    have h1 : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
        ≤ C * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A)) := by
      simpa [mul_assoc] using hC x hxC q hq hqQ z hzlo hzhi
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 1) hR0
    calc (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
        ≤ C * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A)) := h1
      _ ≤ max C 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A)) := h2
      _ = max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A) := by ring
  exact hle.trans hmain

/-- The upper-half mean-square leaf follows from the full-character estimate
(the case `E A x q = ∅` of the exceptional family). The cardinality hypothesis
is not needed for this direction. -/
private theorem leaf_mean_square_upper_of_univ
    (ω : ℝ → ℝ) {ε : ℝ}
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hfull : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := hfull A hA
  refine ⟨max C 1, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right C 1) hx
  have hxC : C ≤ x := le_trans (le_max_left C 1) hx
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by
    have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) :=
      Real.rpow_nonneg (by linarith) _
    linarith
  have hle := sum_compl_le_sum_univ (E A x q)
    (fun χ : DirichletCharacter ℂ q =>
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
    (fun χ => intervalIntegral.integral_nonneg hab (fun y _ => by positivity))
  have hR0 : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
      Real.log x ^ (-A) := by
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hQ0 : (0 : ℝ) ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
    have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _
    have hl0 : (0 : ℝ) ≤ Real.log x ^ (-A) :=
      Real.rpow_nonneg (Real.log_nonneg hx1) _
    positivity
  have hmain : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
      ≤ max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A) := by
    have h1 : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
        ≤ C * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A)) := by
      simpa [mul_assoc] using hC x hxC q hq hqQ z hzlo hzhi
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C 1) hR0
    calc (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
        ≤ C * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A)) := h1
      _ ≤ max C 1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A)) := h2
      _ = max C 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
            Real.log x ^ (-A) := by ring
  exact hle.trans hmain

/-- LEAF: Step 2 of 3. Averaged squared centred short sums on the complement of a
family E whose cardinality is bounded as in the first leaf, in the lower half of
the shift range z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε). The family E and its
cardinality bound are supplied as hypotheses rather than produced, so the leaf
neither builds the exceptional family nor asserts the cardinality bound. -/
theorem leaf_exceptional_cardinality_mean_square_lower
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 3 of 3. Averaged squared centred short sums on the complement of a
family E whose cardinality is bounded as in the first leaf, in the upper half of
the shift range q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z. The family E and its
cardinality bound are supplied as hypotheses rather than produced, so the leaf
neither builds the exceptional family nor asserts the cardinality bound. -/
theorem leaf_exceptional_cardinality_mean_square_upper
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8)
    {E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q)}
    (hcard : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  -- Every summand is the integral of a squared norm, hence nonnegative, so removing
  -- characters can only decrease the sum. It therefore suffices to bound the full
  -- character sum. The cardinality hypothesis hcard bounds |E| from above and cannot
  -- upper-bound ∑ over `univ \ E`; the missing analytic input is the full mean-square
  -- estimate (hypothesis (iv) of Thm2.Theorem2 / RightConditions (iv)), restated here.
  have h_sum_univ : ∃ C : ℝ, (1 : ℝ) ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∀ z : ℝ, q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z → z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by sorry
  obtain ⟨C, hC_one, hC⟩ := h_sum_univ
  refine ⟨C, fun x hx q hq hqQ z hzlo hzhi => _⟩
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hle : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
    ≤ (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2) := by
    apply sum_compl_le_sum_univ
    · intro χ
      -- The integral of a squared norm is nonnegative.
      have hY : (x ^ (11 / 20 + ε) : ℝ) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by
        have hY0 : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
        linarith
      exact intervalIntegral.integral_nonneg hY (fun y _ => by positivity)
  have hsum : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
    ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have h₁ := hC x hx q hq hqQ z hzlo hzhi
    exact h₁
  linarith

/-- Assembly of `leaf_exceptional_cardinality` from the three leaves above. -/
theorem leaf_exceptional_cardinality_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A)  := by
  obtain ⟨E, hE⟩ := leaf_exceptional_cardinality_small_set h4 h9 ω hω hz hε hε8
  have hlow := leaf_exceptional_cardinality_mean_square_lower h4 h9 ω hω hz hε hε8
    (E := E) hE
  have hhigh := leaf_exceptional_cardinality_mean_square_upper h4 h9 ω hω hz hε hε8
    (E := E) hE
  refine ⟨E, ?_⟩
  intro A hA
  obtain ⟨C1, hC1⟩ := hE A hA
  obtain ⟨C2, hC2⟩ := hlow A hA
  obtain ⟨C3, hC3⟩ := hhigh A hA
  let C0 : ℝ := max (max (max C1 C2) C3) 1
  have hC1_le : C1 ≤ C0 := by
    dsimp [C0]
    exact le_trans (le_max_left C1 C2)
      (le_trans (le_max_left (max C1 C2) C3) (le_max_left _ 1))
  have hC2_le : C2 ≤ C0 := by
    dsimp [C0]
    exact le_trans (le_max_right C1 C2)
      (le_trans (le_max_left (max C1 C2) C3) (le_max_left _ 1))
  have hC3_le : C3 ≤ C0 := by
    dsimp [C0]
    exact le_trans (le_max_right (max C1 C2) C3) (le_max_left _ 1)
  have h1_le : (1 : ℝ) ≤ C0 := by dsimp [C0]; exact le_max_right _ 1
  refine ⟨C0, ?_⟩
  intro x hx q hq hqQ
  have hx1 : (1 : ℝ) ≤ x := le_trans h1_le hx
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hlog0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hqpow : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hq0 _
  have hlog2 : (0 : ℝ) ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hlog0 _
  have hRcard : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg hqpow hlog2
  have hRmu : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    apply mul_nonneg
    · apply mul_nonneg
      · exact sq_nonneg _
      · exact Real.rpow_nonneg hx0 _
    · exact Real.rpow_nonneg hlog0 _
  constructor
  · have hcard1 := hC1 x (le_trans hC1_le hx) q hq hqQ
    calc ((E A x q).card : ℝ)
        ≤ C1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := hcard1
      _ = C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
      _ ≤ C0 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
          mul_le_mul_of_nonneg_right hC1_le hRcard
      _ = C0 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by ring
  · intro z hzlo hzhi
    by_cases hsplit : z ≤ q * sieveQ ε x / x ^ (11 / 20 + ε)
    · have hm := hC2 x (le_trans hC2_le hx) q hq hqQ z hzlo hsplit
      calc (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
          ≤ C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hm
        _ = C2 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
        _ ≤ C0 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
            mul_le_mul_of_nonneg_right hC2_le hRmu
        _ = C0 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
    · have hge : q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z := le_of_not_ge hsplit
      have hm := hC3 x (le_trans hC3_le hx) q hq hqQ z hge hzhi
      calc (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℕ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
          ≤ C3 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hm
        _ = C3 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
        _ ≤ C0 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
            mul_le_mul_of_nonneg_right hC3_le hRmu
        _ = C0 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.LowerShortC165
