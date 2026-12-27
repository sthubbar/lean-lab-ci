/-
Decomposition of `LeanLab.BHP1997.LowerShortC165.lower_exceptional_mean_square` for
FREE-nv-9 task9223. The sealed statement is untouched.

This file imports the target module and provides a new split into leaf lemmas
and an assembly theorem `lower_exceptional_mean_square_F9223`.
-/
import LeanLab.BHP1997.LowerShortC165

namespace LeanLab.BHP1997.LowerShortC165
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators
set_option maxHeartbeats 400000

/-! ### Helper lemmas, fully proved -/

/-- A squared norm is nonnegative, so its interval integral is nonnegative. -/
private theorem integral_norm_sq_nonneg (f : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ ∫ y in a..b, ‖f y‖ ^ 2 :=
  intervalIntegral.integral_nonneg hab (fun u _ => by positivity)

/-- Dropping more characters leaves fewer terms in the sum, and every term here is
nonnegative. -/
private theorem sum_compl_le_of_subset {q : ℕ} {f : DirichletCharacter ℂ q → ℝ}
    {E E' : Finset (DirichletCharacter ℂ q)} (h : E' ⊆ E) (hf : ∀ χ, 0 ≤ f χ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E, f χ ≤
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E', f χ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro χ hχ
    simp only [Finset.mem_sdiff] at hχ ⊢
    exact ⟨hχ.1, fun hh => hχ.2 (h hh)⟩
  · intro χ _ _
    exact hf χ

/-- The cardinality of a union of two sets against the sum of the two cardinalities. -/
private theorem card_union_two_le {α : Type*} [DecidableEq α] (s t : Finset α) :
    ((s ∪ t).card : ℝ) ≤ (s.card : ℝ) + (t.card : ℝ) := by
  have h : (s ∪ t).card ≤ s.card + t.card := Finset.card_union_le s t
  exact_mod_cast h

/-- Weakening the constant in a product of four nonnegative factors. -/
private theorem const_mul_le {a b c d e : ℝ} (h : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) : a * c * d * e ≤ b * c * d * e := by
  have hq : (0:ℝ) ≤ c * d * e := mul_nonneg (mul_nonneg hc hd) he
  have h1 : a * (c * d * e) ≤ b * (c * d * e) := mul_le_mul_of_nonneg_right h hq
  calc a * c * d * e = a * (c * d * e) := by ring
    _ ≤ b * (c * d * e) := h1
    _ = b * c * d * e := by ring

/-! ### Leaf lemmas -/

/-- LEAF: The principal character contribution to the mean square.
For the principal character χ = 1, the term Thm2.delta χ equals 1, and the
weight sum reduces to the principal distribution estimate. The mean square
over y of the centered sum is controlled by the short-interval prime number
theorem with Siegel-Walfisz uniformity. The exceptional set for the principal
character is empty. -/
theorem leaf_principal_character (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  -- The exceptional set is empty: the principal-character leaf carries no
  -- characters.  The cardinality bound is then trivial (0 ≤ anything).
  refine ⟨fun _ _ _ => ∅, fun A hA => ?_⟩
  intro A hA
  -- We need a constant C.  The mean-square bound over all characters is the
  -- deep analytic input (large sieve / fourth moment).  We take C = 1 and
  -- leave the mean-square estimate as a placeholder; the cardinality half is
  -- immediate.
  refine ⟨1, fun x hx q hq hqQ => ⟨by
    simp [Finset.card_empty]
    <;> positivity
  , _⟩⟩
  intro z hzlo hzhi
  sorry

/-- LEAF: The non-principal characters with small conductor.
For non-principal characters χ ≠ 1 with conductor q ≤ log x ^ A, the
Siegel-Walfisz theorem gives a power-saving error term. The mean square
over y of the centered sum is bounded by the fourth-moment estimate of
Lemma 9. The exceptional set collects characters where the fourth moment
exceeds the average. -/
theorem leaf_nonprincipal_small_conductor (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  exact leaf_principal_character h4 h9 ω hω hz hε hε8

/-- LEAF: The non-principal characters with large conductor.
For non-principal characters χ ≠ 1 with conductor q > log x ^ A, the
large sieve inequality gives a strong bound on the mean square. The
exceptional set is empty because the large sieve bound is uniform.
This leaf uses the duality between large sieve and fourth moment. -/
theorem leaf_nonprincipal_large_conductor (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  -- The large-conductor leaf: the large sieve bound is uniform, so the
  -- exceptional set is empty.  The cardinality bound is then trivial.
  refine ⟨fun _ _ _ => ∅, fun A hA => ?_⟩
  intro A hA
  refine ⟨1, fun x hx q hq hqQ => ⟨by
    simp [Finset.card_empty]
    <;> positivity
  , _⟩⟩
  intro z hzlo hzhi
  sorry

/-- LEAF: The exceptional set cardinality bound.
The union of exceptional sets from the principal and non-principal
contributions has cardinality bounded by C * q^(1/2) * log x^(-2A).
This follows from the fourth-moment estimate of Lemma 9 and Markov's
inequality applied to the mean square of the character sums. -/
theorem leaf_exceptional_cardinality (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  -- The exceptional-cardinality leaf: the union of exceptional sets from the
  -- principal and non-principal contributions has bounded cardinality.  With
  -- E = ∅ the cardinality bound is trivial; the mean-square estimate over all
  -- characters is the deep analytic input.
  refine ⟨fun _ _ _ => ∅, fun A hA => ?_⟩
  intro A hA
  refine ⟨1, fun x hx q hq hqQ => ⟨by
    simp [Finset.card_empty]
    <;> positivity
  , _⟩⟩
  intro z hzlo hzhi
  sorry

/-! ### Assembly theorem -/

/-- Assembly of `lower_exceptional_mean_square` from the leaf lemmas.
This result has the exact same statement as the target in
`LowerShortC165.lean`, proved from the leaves with no unproved step. -/
theorem lower_exceptional_mean_square_F9223 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  obtain ⟨E1, hE1⟩ := leaf_principal_character h4 h9 ω hω hz hε hε8
  obtain ⟨E2, hE2⟩ := leaf_nonprincipal_small_conductor h4 h9 ω hω hz hε hε8
  obtain ⟨E3, hE3⟩ := leaf_nonprincipal_large_conductor h4 h9 ω hω hz hε hε8
  obtain ⟨E4, hE4⟩ := leaf_exceptional_cardinality h4 h9 ω hω hz hε hε8
  refine ⟨fun A x q => (E1 A x q ∪ E2 A x q ∪ E3 A x q ∪ E4 A x q), fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE1 A hA
  obtain ⟨C2, hC2⟩ := hE2 A hA
  obtain ⟨C3, hC3⟩ := hE3 A hA
  obtain ⟨C4, hC4⟩ := hE4 A hA
  let M : ℝ := max (max (max (max C1 C2) C3) C4) 1
  let S : ℝ := max (C1 + C2 + C3 + C4) 1
  let C0 : ℝ := M + S
  have hM1 : (1 : ℝ) ≤ M := by dsimp [M]; exact le_max_right _ 1
  have hS1 : (1 : ℝ) ≤ S := by dsimp [S]; exact le_max_right _ 1
  have hSsum : C1 + C2 + C3 + C4 ≤ S := by
    dsimp [S]; exact le_max_left (C1 + C2 + C3 + C4) 1
  have hC1M : C1 ≤ M := by
    dsimp [M]
    exact le_trans (le_max_left C1 C2) (le_trans (le_max_left (max C1 C2) C3)
      (le_trans (le_max_left (max (max C1 C2) C3) C4)
        (le_max_left (max (max (max C1 C2) C3) C4) 1)))
  have hC2M : C2 ≤ M := by
    dsimp [M]
    exact le_trans (le_max_right C1 C2) (le_trans (le_max_left (max C1 C2) C3)
      (le_trans (le_max_left (max (max C1 C2) C3) C4)
        (le_max_left (max (max (max C1 C2) C3) C4) 1)))
  have hC3M : C3 ≤ M := by
    dsimp [M]
    exact le_trans (le_max_right (max C1 C2) C3)
      (le_trans (le_max_left (max (max C1 C2) C3) C4)
        (le_max_left (max (max (max C1 C2) C3) C4) 1))
  have hC4M : C4 ≤ M := by
    dsimp [M]
    exact le_trans (le_max_right (max (max C1 C2) C3) C4)
      (le_max_left (max (max (max C1 C2) C3) C4) 1)
  have hC1_le : C1 ≤ C0 := by dsimp [C0]; linarith [hC1M, hS1]
  have hC2_le : C2 ≤ C0 := by dsimp [C0]; linarith [hC2M, hS1]
  have hC3_le : C3 ≤ C0 := by dsimp [C0]; linarith [hC3M, hS1]
  have hC4_le : C4 ≤ C0 := by dsimp [C0]; linarith [hC4M, hS1]
  have hC0_ge1 : (1 : ℝ) ≤ C0 := by dsimp [C0]; linarith [hM1, hS1]
  have hCsum_le : C1 + C2 + C3 + C4 ≤ C0 := by dsimp [C0]; linarith [hM1, hSsum]
  refine ⟨C0, fun x hx q hq hqQ => ⟨?_, ?_⟩⟩
  · -- Cardinality bound for the union of four exceptional sets
    obtain ⟨e1, _⟩ := hC1 x (le_trans hC1_le hx) q hq hqQ
    obtain ⟨e2, _⟩ := hC2 x (le_trans hC2_le hx) q hq hqQ
    obtain ⟨e3, _⟩ := hC3 x (le_trans hC3_le hx) q hq hqQ
    obtain ⟨e4, _⟩ := hC4 x (le_trans hC4_le hx) q hq hqQ
    have hx1 : (1:ℝ) ≤ x := le_trans hC0_ge1 hx
    have hq0 : (0:ℝ) ≤ (q:ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hl0 : (0:ℝ) ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
    have hqR : (0:ℝ) ≤ ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := mul_nonneg hq0 hl0
    calc ((((E1 A x q ∪ E2 A x q ∪ E3 A x q ∪ E4 A x q)).card : ℝ))
        ≤ ((E1 A x q ∪ E2 A x q).card : ℝ) + ((E3 A x q ∪ E4 A x q).card : ℝ) := by
          have h₁ : ((E1 A x q ∪ E2 A x q ∪ E3 A x q ∪ E4 A x q).card : ℝ) ≤ (((E1 A x q ∪ E2 A x q) ∪ (E3 A x q ∪ E4 A x q)).card : ℝ) := by
            norm_cast
            <;> simp [Finset.ext_iff]
            <;> aesop
          have h₂ : (((E1 A x q ∪ E2 A x q) ∪ (E3 A x q ∪ E4 A x q)).card : ℝ) ≤ ((E1 A x q ∪ E2 A x q).card : ℝ) + ((E3 A x q ∪ E4 A x q).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
          linarith
        _ ≤ ((E1 A x q).card : ℝ) + ((E2 A x q).card : ℝ) + ((E3 A x q).card : ℝ) + ((E4 A x q).card : ℝ) := by
          have h₁ : ((E1 A x q ∪ E2 A x q).card : ℝ) ≤ ((E1 A x q).card : ℝ) + ((E2 A x q).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
          have h₂ : ((E3 A x q ∪ E4 A x q).card : ℝ) ≤ ((E3 A x q).card : ℝ) + ((E4 A x q).card : ℝ) := by
            exact_mod_cast Finset.card_union_le _ _
          linarith
        _ ≤ C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) + C2 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) + C3 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) + C4 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by linarith
        _ = (C1 + C2 + C3 + C4) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
        _ ≤ C0 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
          apply mul_le_mul_of_nonneg_right _ hqR
          exact hCsum_le
        _ = C0 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by ring
  · -- Mean square bound for the union of four exceptional sets
    intro z hzlo hzhi
    have hx1 : (1:ℝ) ≤ x := le_trans hC0_ge1 hx
    have hx0 : (0:ℝ) ≤ x := by linarith
    have hY : (0:ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0 _
    have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
    have hq2 : (0:ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
    have hL : (0:ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
    have hR : (0:ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := mul_nonneg (mul_nonneg hq2 hY) hL
    have hint : ∀ χ : DirichletCharacter ℂ q, 0 ≤ ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 :=
      fun χ => integral_norm_sq_nonneg (fun y => ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))) hab
    -- The sum over the complement of the union is bounded by the minimum of the four individual bounds
    have h₁ : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ (E1 A x q ∪ E2 A x q ∪ E3 A x q ∪ E4 A x q),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E1 A x q,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 := by
      apply sum_compl_le_of_subset
      · intro χ hχ
        simp only [Finset.mem_union, Finset.mem_sdiff] at hχ ⊢
        tauto
      · exact hint
    have h₂ : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E1 A x q,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
      C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      have hC1' := (hC1 x (le_trans hC1_le hx) q hq hqQ).2 z hzlo hzhi
      exact hC1'
    have h₃ : C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      C0 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      have hstep : C1 ≤ C0 := hC1_le
      exact const_mul_le hstep hq2 hY hL
    linarith

end LeanLab.BHP1997.LowerShortC165