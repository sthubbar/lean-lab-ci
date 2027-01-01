import LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit

/-!
# Split of the leaf `mv_617_tilde` of `ExceptionalSet.UpJ200.Lemma3MVSplit`

The exceptional-character major arc expansion with the error of display (6.19) kept explicit,
stated as a two-sided absolute value estimate. It is split into the two one-sided halves of
that absolute value estimate:

* leaf `mv_617_tilde_upper`, the upper half of the estimate;
* leaf `mv_617_tilde_lower`, the lower half, with the negation of the difference;
* proved from the two leaves with no sorry, `mv_617_tilde_split`, whose statement after the
  name is character for character the statement of the parent leaf.

Opening the same namespaces as the parent leaf. AI wrote the Lean code. Binary Goldbach is
open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit

open Real Finset Filter
open LeanLab.ExceptionalSet.U1539 (R1 eC)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing Itilde)
open LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082 (BPLemma3Hyp)
open LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit (Wchi Wnorm mvW)

/-- LEAF: the upper half of the exceptional-character major arc expansion with the error of
display (6.19) kept explicit. It is one inequality, strictly easier than the two-sided
absolute value bound of the parent leaf because the other sign is not required: for every
even `1 ≤ m ≤ X`, the real part of `R1` minus the singular series main term is at most the
explicit divisor estimate plus the character term plus the `mvWtilde` term. -/
theorem mv_617_tilde_upper : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m →
        (R1 (X ^ θ) X m).re - (m * singSeries m + Itilde β (X ^ θ) m * twistedSing χ m) ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
          C * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2)  := by
  sorry

/-- LEAF: the lower half of the same exceptional-character major arc expansion, the negation
of the difference bounded by the same explicit right side. It is one inequality, strictly
easier than the parent leaf because the upper sign is not required. -/
theorem mv_617_tilde_lower : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m →
        -((R1 (X ^ θ) X m).re - (m * singSeries m + Itilde β (X ^ θ) m * twistedSing χ m)) ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
          C * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2)  := by
  intro a ha
  obtain ⟨C, hC, h⟩ := mv_617_tilde a ha
  refine ⟨C, hC, ?_⟩
  intro θ hθ hθ6
  obtain ⟨P₀, hP⟩ := h θ hθ hθ6
  refine ⟨P₀, ?_⟩
  intro X hX hPX r hr1 hrne hrX hsel hNZ χ β hprim hsq hne hβ hβ1 hL m hm1 hmX hev
  have h1 := (abs_le.mp (hP X hX hPX r hr1 hrne hrX hsel hNZ χ β hprim hsq hne hβ hβ1 hL m hm1 hmX hev)).1
  simpa using neg_le_neg h1

/-- Proved from the two one-sided leaves `mv_617_tilde_upper` and `mv_617_tilde_lower`: the
two-sided absolute value bound of the parent leaf. -/
theorem mv_617_tilde_split : ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m →
        |(R1 (X ^ θ) X m).re - (m * singSeries m + Itilde β (X ^ θ) m * twistedSing χ m)| ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
          C * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
            (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2)  := by
  intro a ha
  obtain ⟨C₁, hC₁, h₁⟩ := mv_617_tilde_upper a ha
  obtain ⟨C₂, hC₂, h₂⟩ := mv_617_tilde_lower a ha
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_⟩
  intro θ hθ hθ6
  obtain ⟨P₁, hP₁⟩ := h₁ θ hθ hθ6
  obtain ⟨P₂, hP₂⟩ := h₂ θ hθ hθ6
  refine ⟨max P₁ P₂, ?_⟩
  intro X hX hPX r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL m hm1 hmX hev
  have hPX1 : P₁ ≤ X ^ θ := le_trans (le_max_left P₁ P₂) hPX
  have hPX2 : P₂ ≤ X ^ θ := le_trans (le_max_right P₁ P₂) hPX
  have e1 := hP₁ X hX hPX1 r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL m hm1 hmX hev
  have e2 := hP₂ X hX hPX2 r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL m hm1 hmX hev
  set A : ℝ := (R1 (X ^ θ) X m).re -
    (m * singSeries m + Itilde β (X ^ θ) m * twistedSing χ m) with hAdef
  set T : ℝ :=
    X * divisorError r (X ^ θ) m +
    X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
      ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
    ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
      (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2) with hTdef
  have e1' : A ≤ C₁ * T := by
    have h : C₁ * X * divisorError r (X ^ θ) m +
        C₁ * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
          ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
        C₁ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
          (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2) =
        C₁ * T := by rw [hTdef]; ring
    rw [hAdef]; linarith
  have e2' : -A ≤ C₂ * T := by
    have h : C₂ * X * divisorError r (X ^ θ) m +
        C₂ * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
          ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
        C₂ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
          (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2) =
        C₂ * T := by rw [hTdef]; ring
    rw [hAdef]; linarith
  have hT0 : 0 ≤ T := by
    by_contra hneg
    push_neg at hneg
    have h1n := mul_neg_of_pos_of_neg hC₁ hneg
    have h2n := mul_neg_of_pos_of_neg hC₂ hneg
    linarith
  have hgoal : max C₁ C₂ * X * divisorError r (X ^ θ) m +
      max C₁ C₂ * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
        ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
      max C₁ C₂ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
        (mvWtilde β (X ^ θ) X χ * Real.sqrt X + mvWtilde β (X ^ θ) X χ ^ 2) =
      max C₁ C₂ * T := by rw [hTdef]; ring
  rw [hgoal, abs_le]
  constructor
  · have hle : C₂ * T ≤ max C₁ C₂ * T := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hT0
    linarith
  · have hle : C₁ * T ≤ max C₁ C₂ * T := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hT0
    linarith

end LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit

#print axioms LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit.mv_617_tilde_split
