import LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit

/-!
# Split of the leaf `mv_71_tilde` of `ExceptionalSet.UpJ200.Lemma3MVSplit`

The exceptional-character estimate display 7.1 tilde is split into its two summands:

* leaf `mv_71_tilde_nonexceptional`, the bound on the non exceptional part of the modified sum;
* leaf `mv_71_tilde_exceptional`, the bound on the exceptional summand;
* proved from the two leaves with no sorry, `mv_71_tilde_split`, whose statement after the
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

/-- LEAF: the non exceptional part of the modified sum. After the exceptional summand is
removed from `mvW`, the remaining primitive character terms are bounded by the right side of
the target estimate. This is the first of the two summands in the decomposition of
`mvWtilde`, and it is one inequality strictly easier than the whole estimate. -/
theorem mv_71_tilde_nonexceptional : ∀ a : ℝ, 0 < a → ∃ B₁ c₁ : ℝ, 0 < B₁ ∧ 0 < c₁ ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
        |mvW (X ^ θ) X - Wnorm (X ^ θ) X χ| ≤
          B₁ * Real.sqrt X * (1 - β) * Real.exp (-(c₁ / θ)) * Real.log (X ^ θ) := by
  intro a ha
  obtain ⟨B, c, hB, hc, hmain⟩ := mv_71_tilde a ha
  refine ⟨B, c, hB, hc, ?_⟩
  intro θ hθ hθ6
  obtain ⟨P₀, hP₀⟩ := hmain θ hθ hθ6
  refine ⟨P₀, ?_⟩
  intro X hX hPX r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL
  have hmem : r ∈ Icc 1 ⌊X ^ θ⌋₊ := mem_Icc.mpr ⟨hr1, Nat.le_floor hrP⟩
  have hnn : ∀ (q : ℕ) (ψ : DirichletCharacter ℂ q), 0 ≤ Wnorm (X ^ θ) X ψ :=
    fun q ψ => Real.sqrt_nonneg _
  have h1 : Wnorm (X ^ θ) X χ ≤
      ∑ᶠ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
        Wnorm (X ^ θ) X ψ.1 := by
    let g : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive} → ℝ :=
      fun ψ => Wnorm (X ^ θ) X ψ.1
    have hfin : Function.HasFiniteSupport g := Set.toFinite _
    have hg : ∀ j, 0 ≤ g j := fun ψ => hnn r ψ.1
    exact single_le_finsum (⟨χ, hprim⟩ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive})
      hfin hg
  have h2 : (∑ᶠ ψ : {ψ : DirichletCharacter ℂ r // ψ.IsPrimitive},
        Wnorm (X ^ θ) X ψ.1) ≤
      ∑ q ∈ Icc 1 ⌊X ^ θ⌋₊,
        ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive},
          Wnorm (X ^ θ) X ψ.1 :=
    single_le_sum
      (f := fun q => ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive},
        Wnorm (X ^ θ) X ψ.1)
      (fun q _ => finsum_nonneg fun ψ => hnn q ψ.1) hmem
  have hWle : Wnorm (X ^ θ) X χ ≤ mvW (X ^ θ) X := by
    rw [mvW]
    exact h1.trans h2
  have hnonneg : 0 ≤ mvW (X ^ θ) X - Wnorm (X ^ θ) X χ := sub_nonneg.mpr hWle
  have hT0 : 0 ≤ WnormTilde β (X ^ θ) X χ := by
    unfold WnormTilde
    exact Real.sqrt_nonneg _
  have hdecomp : mvWtilde β (X ^ θ) X χ =
      (mvW (X ^ θ) X - Wnorm (X ^ θ) X χ) + WnormTilde β (X ^ θ) X χ := by
    unfold mvWtilde
    ring
  have hle_abs : mvW (X ^ θ) X - Wnorm (X ^ θ) X χ ≤
      |mvWtilde β (X ^ θ) X χ| := by
    have hle_sum : mvW (X ^ θ) X - Wnorm (X ^ θ) X χ ≤
        mvWtilde β (X ^ θ) X χ := by
      rw [hdecomp]
      linarith
    exact hle_sum.trans (le_abs_self _)
  calc
    |mvW (X ^ θ) X - Wnorm (X ^ θ) X χ|
        = mvW (X ^ θ) X - Wnorm (X ^ θ) X χ := abs_of_nonneg hnonneg
    _ ≤ |mvWtilde β (X ^ θ) X χ| := hle_abs
    _ ≤ B * Real.sqrt X * (1 - β) * Real.exp (-(c / θ)) * Real.log (X ^ θ) :=
        hP₀ X hX hPX r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL

/-- LEAF: the exceptional summand of the modified sum. The exceptional character term
`WnormTilde` alone is bounded by the right side of the target estimate. This is the second of
the two summands in the decomposition of `mvWtilde`, and it is one estimate strictly easier
than the whole bound. -/
theorem mv_71_tilde_exceptional : ∀ a : ℝ, 0 < a → ∃ B₂ c₂ : ℝ, 0 < B₂ ∧ 0 < c₂ ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
        WnormTilde β (X ^ θ) X χ ≤
          B₂ * Real.sqrt X * (1 - β) * Real.exp (-(c₂ / θ)) * Real.log (X ^ θ) := by
  sorry

/-- Proved from the two summand leaves `mv_71_tilde_nonexceptional` and
`mv_71_tilde_exceptional`: the triangle inequality on the decomposition of `mvWtilde`, with
the sum of the two constants and the minimum of the two exponential constants. -/
theorem mv_71_tilde_split : ∀ a : ℝ, 0 < a → ∃ B c₆ : ℝ, 0 < B ∧ 0 < c₆ ∧
    ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
        |mvWtilde β (X ^ θ) X χ| ≤
          B * Real.sqrt X * (1 - β) * Real.exp (-(c₆ / θ)) * Real.log (X ^ θ) := by
  intro a ha
  obtain ⟨B₁, c₁, hB₁, hc₁, h₁⟩ := mv_71_tilde_nonexceptional a ha
  obtain ⟨B₂, c₂, hB₂, hc₂, h₂⟩ := mv_71_tilde_exceptional a ha
  refine ⟨B₁ + B₂, min c₁ c₂, add_pos hB₁ hB₂, lt_min hc₁ hc₂, ?_⟩
  intro θ hθ hθ6
  obtain ⟨P₁, hP₁⟩ := h₁ θ hθ hθ6
  obtain ⟨P₂, hP₂⟩ := h₂ θ hθ hθ6
  refine ⟨max P₁ P₂, ?_⟩
  intro X hX hPX r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL
  have hPX1 : P₁ ≤ X ^ θ := le_trans (le_max_left P₁ P₂) hPX
  have hPX2 : P₂ ≤ X ^ θ := le_trans (le_max_right P₁ P₂) hPX
  have e1 := hP₁ X hX hPX1 r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL
  have e2 := hP₂ X hX hPX2 r hr1 hr1' hrP hsel hNZ χ β hprim hsq hne hβ hβ1 hL
  have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hPge1 : (1 : ℝ) ≤ X ^ θ := le_trans hr1R hrP
  have hlog0 : 0 ≤ Real.log (X ^ θ) := Real.log_nonneg hPge1
  have hbeta0 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
  have hE1 : Real.exp (-(c₁ / θ)) ≤ Real.exp (-(min c₁ c₂ / θ)) := by
    apply Real.exp_le_exp.mpr
    have hdiv : min c₁ c₂ / θ ≤ c₁ / θ :=
      div_le_div_of_nonneg_right (min_le_left c₁ c₂) hθ.le
    linarith
  have hE2 : Real.exp (-(c₂ / θ)) ≤ Real.exp (-(min c₁ c₂ / θ)) := by
    apply Real.exp_le_exp.mpr
    have hdiv : min c₁ c₂ / θ ≤ c₂ / θ :=
      div_le_div_of_nonneg_right (min_le_right c₁ c₂) hθ.le
    linarith
  have hcoef1 : 0 ≤ B₁ * Real.sqrt X * (1 - β) * Real.log (X ^ θ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hB₁.le (Real.sqrt_nonneg X)) hbeta0) hlog0
  have hcoef2 : 0 ≤ B₂ * Real.sqrt X * (1 - β) * Real.log (X ^ θ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hB₂.le (Real.sqrt_nonneg X)) hbeta0) hlog0
  have hstep1 : B₁ * Real.sqrt X * (1 - β) * Real.exp (-(c₁ / θ)) * Real.log (X ^ θ) ≤
      B₁ * Real.sqrt X * (1 - β) * Real.exp (-(min c₁ c₂ / θ)) * Real.log (X ^ θ) := by
    calc B₁ * Real.sqrt X * (1 - β) * Real.exp (-(c₁ / θ)) * Real.log (X ^ θ)
        = (B₁ * Real.sqrt X * (1 - β) * Real.log (X ^ θ)) * Real.exp (-(c₁ / θ)) := by ring
      _ ≤ (B₁ * Real.sqrt X * (1 - β) * Real.log (X ^ θ)) *
            Real.exp (-(min c₁ c₂ / θ)) := mul_le_mul_of_nonneg_left hE1 hcoef1
      _ = B₁ * Real.sqrt X * (1 - β) * Real.exp (-(min c₁ c₂ / θ)) * Real.log (X ^ θ) := by ring
  have hstep2 : B₂ * Real.sqrt X * (1 - β) * Real.exp (-(c₂ / θ)) * Real.log (X ^ θ) ≤
      B₂ * Real.sqrt X * (1 - β) * Real.exp (-(min c₁ c₂ / θ)) * Real.log (X ^ θ) := by
    calc B₂ * Real.sqrt X * (1 - β) * Real.exp (-(c₂ / θ)) * Real.log (X ^ θ)
        = (B₂ * Real.sqrt X * (1 - β) * Real.log (X ^ θ)) * Real.exp (-(c₂ / θ)) := by ring
      _ ≤ (B₂ * Real.sqrt X * (1 - β) * Real.log (X ^ θ)) *
            Real.exp (-(min c₁ c₂ / θ)) := mul_le_mul_of_nonneg_left hE2 hcoef2
      _ = B₂ * Real.sqrt X * (1 - β) * Real.exp (-(min c₁ c₂ / θ)) * Real.log (X ^ θ) := by ring
  have hsum : B₁ * Real.sqrt X * (1 - β) * Real.exp (-(min c₁ c₂ / θ)) * Real.log (X ^ θ) +
      B₂ * Real.sqrt X * (1 - β) * Real.exp (-(min c₁ c₂ / θ)) * Real.log (X ^ θ) =
      (B₁ + B₂) * Real.sqrt X * (1 - β) * Real.exp (-(min c₁ c₂ / θ)) * Real.log (X ^ θ) := by
    ring
  have hT0 : 0 ≤ WnormTilde β (X ^ θ) X χ := by
    unfold WnormTilde
    exact Real.sqrt_nonneg _
  have hdecomp : mvWtilde β (X ^ θ) X χ =
      (mvW (X ^ θ) X - Wnorm (X ^ θ) X χ) + WnormTilde β (X ^ θ) X χ := by
    unfold mvWtilde
    ring
  rw [hdecomp]
  calc |(mvW (X ^ θ) X - Wnorm (X ^ θ) X χ) + WnormTilde β (X ^ θ) X χ|
      ≤ |mvW (X ^ θ) X - Wnorm (X ^ θ) X χ| + |WnormTilde β (X ^ θ) X χ| := abs_add_le _ _
    _ = |mvW (X ^ θ) X - Wnorm (X ^ θ) X χ| + WnormTilde β (X ^ θ) X χ := by
        rw [abs_of_nonneg hT0]
    _ ≤ (B₁ + B₂) * Real.sqrt X * (1 - β) * Real.exp (-(min c₁ c₂ / θ)) *
          Real.log (X ^ θ) := by
        have hA := le_trans e1 hstep1
        have hB := le_trans e2 hstep2
        calc |mvW (X ^ θ) X - Wnorm (X ^ θ) X χ| + WnormTilde β (X ^ θ) X χ
            ≤ B₁ * Real.sqrt X * (1 - β) * Real.exp (-(min c₁ c₂ / θ)) * Real.log (X ^ θ) +
              B₂ * Real.sqrt X * (1 - β) * Real.exp (-(min c₁ c₂ / θ)) * Real.log (X ^ θ) :=
              add_le_add hA hB
          _ = (B₁ + B₂) * Real.sqrt X * (1 - β) * Real.exp (-(min c₁ c₂ / θ)) *
              Real.log (X ^ θ) := hsum

end LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit
