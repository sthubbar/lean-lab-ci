import LeanLab.ExceptionalSet.KnapowskiTuran1129

/-!
Knapowski 1962, sections 3 to 6, the coarse LEAF
`KnapowskiTuran1129.leaf_knapowski_sections3to6_1129`, split one LEAF per
printed display group.

Source read on the rendered page images, pages 169 to 175:
S. Knapowski, On Linnik's theorem concerning exceptional L-zeros,
Publ. Math. Debrecen 9 (1962) 168 to 178.

Definitions, each the object of a printed display:
* `fKnap1129`, the function `f(s, χ) = L(s, χ) L(s + δ₁, χ χ₁)`, page 169.
* `lamKnap1129`, `λ' = δ' log kU'`, page 170.
* `kerKnap1129`, the kernel `e^(Aw) (e^(Bw) - e^(-Bw)) / (2Bw)`, page 172.
* `JrKnap1129`, the integral `J_r(ρ')` of page 172, first display, with
  `A = 2α/δ'`, `B = α/δ'` of page 171.
* `aKnap1129`, the coefficients `a_ρ` after display (4.2), page 173.
* `zerosKnap1129`, `nearQKnap1129`, `zeroSumKnap1129`, `absZeroSumKnap1129`:
  the zeros of `f` right of the line `σ = -1/2`, the square `Q(γ', δ')` of
  lemma (iii), and the sums `Σ a_ρ^r` of (4.2), (5.1) and `I` of section 5,
  zeros counted with multiplicity.

LEAFs:
* `leaf_knapowski_display36_1129`, MEDIUM: (3.3) to (3.6), page 172.
* `leaf_knapowski_display41_42_1129`, HARD: (4.1), (4.2), pages 172 to 173.
* `leaf_knapowski_display51_far_1129`, HARD: section 5, the bound
  `I < c₂₃ λ' / α^r` for the zeros outside `Q(γ', δ')`, pages 173 to 175.
* `leaf_knapowski_lemma_iii_near_1129`, HARD: the use of lemma (iii) in (6.1),
  `N ≤ M`, zeros counted with multiplicity, page 175.
* The Turan step (6.1) uses the existing LEAF
  `KnapowskiTuran1129.leaf_turan_second_main1129`.

PROVED pieces: the split of the zero sum giving (5.1), `display51_split1129`;
Turan for weighted finite families, `turan_weighted1129`; display (6.1),
`display61_1129`; the choice of `α` in (6.2), `alpha_choice1129`; and the
assembly `knapowski_sections3to6_of_split1129` whose conclusion is
`type_of% @leaf_knapowski_sections3to6_1129`. The assembly also uses lemma
(ii) through the existing LEAF `leaf_principal_zero_free1129`.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiTuran1129

/-- Knapowski 1962 page 169, section 2: `f(s, χ) = L(s, χ) L(s + δ₁, χ χ₁)`.
At `s = β₁` the Lean value is not the printed one when `χ = χ₁`, see the
note in `KnapowskiTuran1129`; every statement below excludes `s = β₁`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def fKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ : ℝ) (s : ℂ) : ℂ :=
  χ.LFunction s * (χ * χ₁).LFunction (s + (δ₁ : ℂ))

/-- Knapowski 1962 page 170, after lemma (i): `λ' = δ' log kU'` with
`δ' = 1 - β'`, `U' = 1 + |γ'|`, for the zero `ρ' = β' + i γ'`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def lamKnap1129 (m : ℕ) (ρ : ℂ) : ℝ :=
  (1 - ρ.re) * Real.log (m * (1 + |ρ.im|))

/-- Knapowski 1962 page 172, the kernel in braces in `J_r`:
`e^(Aw) (e^(Bw) - e^(-Bw)) / (2Bw)`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def kerKnap1129 (A B : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (A * w) * ((Complex.exp (B * w) - Complex.exp (-(B * w))) / (2 * B * w))

/-- Knapowski 1962 page 172, first display:
`J_r(ρ') = -(1/2πi) ∫_(2) {e^(Aw) (e^(Bw) - e^(-Bw)) / (2Bw)}^r f'/f(ρ' + w) dw`
with `A = 2α/δ'`, `B = α/δ'`, page 171, `δ' = 1 - Re ρ'`. On the line
`w = 2 + it`, `dw = i dt`, so the factor is `-(1/2π)`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def JrKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (δ₁ α : ℝ) (ρ : ℂ)
    (r : ℕ) : ℂ :=
  -(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t : ℝ,
    kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (2 + t * Complex.I) ^ r *
      logDeriv (fKnap1129 χ₁ χ δ₁) (ρ + (2 + t * Complex.I))

/-- Knapowski 1962 page 173, after (4.2):
`a_ρ = e^(A(ρ-ρ')) (e^(B(ρ-ρ')) - e^(-B(ρ-ρ'))) / (2B(ρ-ρ'))` for `ρ ≠ ρ'`
and `a_ρ' = 1`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def aKnap1129 (α : ℝ) (ρ z : ℂ) : ℂ :=
  if z = ρ then 1 else kerKnap1129 (2 * α / (1 - ρ.re)) (α / (1 - ρ.re)) (z - ρ)

/-- Knapowski 1962 page 172, (4.1): the zeros `ρ` of `f(s)` over which the
residue sum runs, those right of the line `σ = -1/2` to which the contour is
moved, with `s = β₁` excluded.
AI wrote the Lean code. Binary Goldbach is open. -/
def zerosKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ) : Set ℂ :=
  {z | z ≠ (β₁ : ℂ) ∧ -1 / 2 < z.re ∧ fKnap1129 χ₁ χ (1 - β₁) z = 0}

/-- Knapowski 1962 page 171 lemma (iii) and page 173: the square
`Q(γ', δ')`: `γ' - δ' ≤ t ≤ γ' + δ'`, `1 - 2δ' ≤ σ ≤ 1`.
AI wrote the Lean code. Binary Goldbach is open. -/
def nearQKnap1129 (ρ : ℂ) : Set ℂ :=
  {z | |z.im - ρ.im| ≤ 1 - ρ.re ∧ 1 - 2 * (1 - ρ.re) ≤ z.re ∧ z.re ≤ 1}

/-- Knapowski 1962 (4.2), (5.1), (6.1): `Σ_{ρ ∈ S} a_ρ^r`, each zero counted
with its multiplicity, the order of `f` there.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def zeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℂ :=
  ∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℂ) * aKnap1129 α ρ z ^ r) z

/-- Knapowski 1962 page 173, section 5: `I = Σ_{ρ ∈ S} |a_ρ|^r`, each zero
counted with its multiplicity.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def absZeroSumKnap1129 {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ α : ℝ)
    (ρ : ℂ) (S : Set ℂ) (r : ℕ) : ℝ :=
  ∑' z : ℂ, S.indicator
    (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) * ‖aKnap1129 α ρ z‖ ^ r) z

/-- LEAF: Knapowski 1962 page 172, displays (3.3), (3.4), (3.5), (3.6). Class MEDIUM.
Term by term integration of the Dirichlet series of `f'/f`, the vanishing of
`R_r(n, A, B)` outside `e^((A-B)r) ≤ n ≤ e^((A+B)r)`, the bound
`|R_r| ≤ 2/(Bπ) < δ'/α`, and then `log p ≤ 3αc₁₃ log kU'`, `λ' ≤ e^λ'`:
`|J_r(ρ')| ≤ 3c₁₃ e^((3αc₁₃+1)λ') Σ_{(kU')^h₁ ≤ p^m ≤ (kU')^h₂} (1 + χ₁(p^m) p^(-mδ₁)) / p^m`
with `h₁ = αc₁₂`, `h₂ = 3αc₁₃`, for every integer `r` in the range (3.1),
`c₁₂ λ' ≤ r ≤ c₁₃ λ'`. The printed `r ≥ 12` of (3.2) is weakened to `r ≥ 2`,
all that (3.5) needs. Here `χ₁` is real, `χ₁ * χ₁ = 1`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_display36_1129 : ∀ c₁₂ c₁₃ α : ℝ, 0 < c₁₂ → c₁₂ ≤ c₁₃ → 1 < α →
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      β₁ < 1 → χ₁ * χ₁ = 1 → χ ≠ 1 →
      ∀ ρ : ℂ, 1 / 2 ≤ ρ.re → ρ.re < 1 →
      ∀ r : ℕ, 2 ≤ r → c₁₂ * lamKnap1129 m ρ ≤ r → (r : ℝ) ≤ c₁₃ * lamKnap1129 m ρ →
        ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ r‖ ≤
          3 * c₁₃ * Real.exp ((3 * α * c₁₃ + 1) * lamKnap1129 m ρ) *
            primePowSum1129 χ₁ (1 - β₁) (α * c₁₂) (3 * α * c₁₃) (m * (1 + |ρ.im|)) := by
  sorry

/-- LEAF: Knapowski 1962 pages 172 to 173, displays (4.1) and (4.2). Class HARD.
The theorem of residues moves the line of `J_r` to `Re w = -1/2 - β'`; the
residue at `w = ρ - ρ'` is `a_ρ^r` times the multiplicity, and with
`|f'/f(ρ' + w)| ≤ c₁₄ log k(|t| + |γ'| + 1)` on the new line, Prachar page 227,
and `r ≥ c₁₂ λ'`, `c₁₂ ≥ 12`, the new integral is below `1/α^r` for
`k ≥ c₁₆`. So `|J_r(ρ')| ≥ |Σ_ρ a_ρ^r| - 1/α^r`. The conclusion also states
the absolute convergence of `Σ_ρ |a_ρ|^r`, which (4.1) uses silently.
The constant `c₀` of the range (1.2) and the threshold `K` may depend on `α`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_display41_42_1129 : ∀ c₁₂ α : ℝ, 12 ≤ c₁₂ → 1 < α →
    ∃ c₀ K : ℝ, 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
      ∀ r : ℕ, 12 ≤ r → c₁₂ * lamKnap1129 m ρ ≤ r →
        Summable (fun z : ℂ => (zerosKnap1129 χ₁ χ β₁).indicator
          (fun z => (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) *
            ‖aKnap1129 α ρ z‖ ^ r) z) ∧
        ‖zeroSumKnap1129 χ₁ χ β₁ α ρ (zerosKnap1129 χ₁ χ β₁) r‖ - 1 / α ^ r ≤
          ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ r‖ := by
  sorry

/-- LEAF: Knapowski 1962 pages 173 to 175, section 5 up to the bound
`I < c₂₃ λ'/α^r` before (5.1). Class HARD. The zeros outside `Q(γ', δ')`
are covered by the squares `K_μν`, `K_μ`, the domains `D₁`, `D₂` and their
mirror images; lemma (iii) counts them, lemma (i), here the hypotheses
(2.3), (2.4), empties the rest, and `12 ≤ r ≤ c₁₃ λ'` with
`3r/(δ' log kU) < 7c₁₃` sums the geometric series. The constant `c₂₃`
depends on `c₁₂`, `c₁₃` and lemma (iii) only, not on `α`; the threshold
`k₀(α)` does. Hypotheses as in the coarse LEAF.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_display51_far_1129 : ∀ c₁₂ c₁₃ : ℝ, 12 ≤ c₁₂ → c₁₂ ≤ c₁₃ →
    ∃ c₂₃ : ℝ, 0 < c₂₃ ∧ ∀ α : ℝ, 1 < α → ∃ c₀ K : ℝ, 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          ∀ ρ' : ℂ, ρ' ≠ (β₁ : ℂ) →
            χ.LFunction ρ' * (χ * χ₁).LFunction (ρ' + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            ρ₀.re ≤ ρ'.re → ρ'.re < 1 →
            |ρ'.im - ρ₀.im| ≤
              Real.exp (5 * α) * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))) →
            (∀ s : ℂ, ρ'.re + 1 / (α * Real.log (m * (1 + |ρ₀.im|))) ≤ s.re → s.re ≤ 2 →
              |s.im - ρ'.im| ≤ Real.exp (4 * α) → s ≠ (β₁ : ℂ) →
              χ.LFunction s * (χ * χ₁).LFunction (s + ((1 - β₁ : ℝ) : ℂ)) ≠ 0) →
            ∀ r : ℕ, 12 ≤ r → c₁₂ * lamKnap1129 m ρ' ≤ r → (r : ℝ) ≤ c₁₃ * lamKnap1129 m ρ' →
              absZeroSumKnap1129 χ₁ χ β₁ α ρ'
                  (zerosKnap1129 χ₁ χ β₁ \ nearQKnap1129 ρ') r ≤
                c₂₃ * lamKnap1129 m ρ' / α ^ r := by
  sorry

/-- LEAF: Knapowski 1962 page 175, the use of lemma (iii), display (2.5) page
171, in (6.1): `N ≤ M`. Class HARD. With `ω = δ' ≤ 1/2`, `t₀ = γ'`, the
zeros of `f` in `Q(γ', δ')` are finitely many, and counted with multiplicity
they number at most `c₉ δ' log k(|γ'| + 1) = c₉ λ'`. Also `ρ'` itself is
counted, with multiplicity at least 1, so `N ≥ 1`, which the print uses
silently. DECISION: counted with multiplicity, unlike the existing
`leaf_knapowski_lemma_iii_1129`, because Turan (1.6) takes the list
`a_ρ` with repetitions.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem leaf_knapowski_lemma_iii_near_1129 : ∃ c₉ c₀ K : ℝ, 0 < c₉ ∧ 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
        (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ).Finite ∧
        1 ≤ analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) ρ ∧
        ∑ᶠ z ∈ zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ,
            (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) ≤
          c₉ * lamKnap1129 m ρ := by
  sorry

/-- Knapowski 1962 page 175, (5.1) from (4.2) and the bound on `I`: the sum
over all zeros splits into the sum over `Q(γ', δ')` and the rest, and the
rest is at most `I` in norm. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display51_split1129 (S Q : Set ℂ) (g : ℂ → ℂ)
    (hs : Summable fun z => S.indicator (fun z => ‖g z‖) z) :
    ‖∑' z, (S ∩ Q).indicator g z‖ - ∑' z, (S \ Q).indicator (fun z => ‖g z‖) z ≤
      ‖∑' z, S.indicator g z‖ := by
  have hb : ∀ (T : Set ℂ), T ⊆ S → ∀ z, ‖T.indicator g z‖ ≤ S.indicator (fun z => ‖g z‖) z := by
    intro T hT z
    rw [norm_indicator_eq_indicator_norm]
    by_cases h : z ∈ T
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hT h)]
    · rw [Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) z
  have h1 : Summable ((S ∩ Q).indicator g) :=
    Summable.of_norm_bounded hs (hb _ Set.inter_subset_left)
  have h2 : Summable ((S \ Q).indicator g) :=
    Summable.of_norm_bounded hs (hb _ Set.sdiff_subset)
  have h2n : Summable fun z => ‖(S \ Q).indicator g z‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb _ Set.sdiff_subset) hs
  have hsplit : ∀ z, S.indicator g z = (S ∩ Q).indicator g z + (S \ Q).indicator g z := by
    intro z
    by_cases hS : z ∈ S <;> by_cases hQ : z ∈ Q <;> simp [Set.indicator, hS, hQ]
  rw [tsum_congr hsplit, h1.tsum_add h2]
  have hn : ‖∑' z, (S \ Q).indicator g z‖ ≤ ∑' z, (S \ Q).indicator (fun z => ‖g z‖) z := by
    refine (norm_tsum_le_tsum_norm h2n).trans (le_of_eq ?_)
    exact tsum_congr (fun z => norm_indicator_eq_indicator_norm g z)
  have h3 := norm_add_le (∑' z, (S ∩ Q).indicator g z + ∑' z, (S \ Q).indicator g z)
    (-∑' z, (S \ Q).indicator g z)
  rw [add_neg_cancel_right, norm_neg] at h3
  linarith

/-- Turan's theorem (1.6), the LEAF `leaf_turan_second_main1129`, applied to
a finite family `a(z)`, `z ∈ F`, each repeated `w(z)` times, with one member
of norm at least 1 and positive weight: the form used in (6.1), where the
family is `a_ρ`, `ρ ∈ Q(γ', δ')`, with multiplicities and `a_ρ' = 1`.
PROVED, CONDITIONAL ON the Turan LEAF.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem turan_weighted1129 (hT : type_of% @leaf_turan_second_main1129)
    (F : Finset ℂ) (w : ℂ → ℕ) (a : ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ∈ F) (hw : 1 ≤ w z₀)
    (ha : 1 ≤ ‖a z₀‖) (g M : ℝ) (hg : 0 < g)
    (hN : ((∑ z ∈ F, w z : ℕ) : ℝ) ≤ M) :
    ∃ κ : ℕ, g ≤ κ ∧ (κ : ℝ) ≤ g + M ∧
      (M / (23 * (g + M))) ^ M ≤ ‖∑ z ∈ F, (w z : ℂ) * a z ^ κ‖ := by
  set s : Multiset ℂ := F.val.bind (fun z => Multiset.replicate (w z) (a z)) with hs
  set l : List ℂ := s.toList with hl
  have hsum : ∀ κ : ℕ, ∑ z ∈ F, (w z : ℂ) * a z ^ κ = (l.map (· ^ κ)).sum := by
    intro κ
    have e1 : (l.map (· ^ κ)).sum = (s.map (· ^ κ)).sum := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, hl, Multiset.coe_toList]
    rw [e1, hs, Multiset.map_bind, Multiset.sum_bind, Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  have hlen : l.length = ∑ z ∈ F, w z := by
    rw [hl, Multiset.length_toList, hs, Multiset.card_bind, Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  have hmem : a z₀ ∈ l := by
    rw [hl, Multiset.mem_toList, hs, Multiset.mem_bind]
    exact ⟨z₀, hz₀, Multiset.mem_replicate.2 ⟨by omega, rfl⟩⟩
  have hNpos : 0 < l.length := List.length_pos_of_mem hmem
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
  let z' : Fin l.length → ℂ := fun i => l.get i
  let f : Fin l.length → ℝᵒᵈ := fun i => OrderDual.toDual ‖z' i‖
  let σ := Tuple.sort f
  have hmono := Tuple.monotone_sort f
  have hanti : Antitone fun i => ‖z' (σ i)‖ := fun i i' hii' =>
    OrderDual.toDual_le_toDual.1 (hmono hii')
  have hNM : (l.length : ℝ) ≤ M := by rw [hlen]; exact hN
  obtain ⟨κ, h1, h2, h3⟩ := hT hNpos (fun i => z' (σ i)) hanti g M hg hNM
  refine ⟨κ, h1, h2, ?_⟩
  have hperm : ∑ i, z' (σ i) ^ κ = ∑ z ∈ F, (w z : ℂ) * a z ^ κ := by
    rw [Equiv.sum_comp σ (fun i => z' i ^ κ), hsum]
    exact Fin.sum_univ_fun_getElem l (· ^ κ)
  have hmax : 1 ≤ ‖z' (σ ⟨0, hNpos⟩)‖ := by
    have h0 : (⟨0, hNpos⟩ : Fin l.length) ≤ σ.symm j := Fin.mk_le_of_le_val (Nat.zero_le _)
    have := hanti h0
    simp only [Equiv.apply_symm_apply] at this
    have hz : z' j = a z₀ := hj
    rw [hz] at this
    linarith
  have hM : 0 < M := lt_of_lt_of_le (by exact_mod_cast hNpos) hNM
  have hbase : 0 ≤ (M / (23 * (g + M))) ^ M :=
    Real.rpow_nonneg (div_nonneg hM.le (by positivity)) _
  calc (M / (23 * (g + M))) ^ M
      ≤ (M / (23 * (g + M))) ^ M * ‖z' (σ ⟨0, hNpos⟩)‖ ^ κ :=
        le_mul_of_one_le_right hbase (one_le_pow₀ hmax)
    _ ≤ ‖∑ i, z' (σ i) ^ κ‖ := h3
    _ = ‖∑ z ∈ F, (w z : ℂ) * a z ^ κ‖ := by rw [hperm]

/-- Knapowski 1962 page 175, display (6.1): with `g = c₁₂ λ'`, `M = c₉ λ'`
in (1.6), `N ≤ M` from lemma (iii), there is an integer `r` in the range
(3.1), `c₁₂ λ' ≤ r ≤ c₁₃ λ'`, `c₁₃ = c₁₂ + c₉`, with
`S_r = |Σ_{ρ ∈ Q(γ',δ')} a_ρ^r| ≥ (c₉ / (23 c₁₃))^(c₉ λ')`. Printed with `>`,
here with `≥`, which is what (1.6) gives. PROVED, CONDITIONAL ON the Turan
LEAF and the lemma (iii) LEAF `leaf_knapowski_lemma_iii_near_1129`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem display61_1129 (hT : type_of% @leaf_turan_second_main1129)
    (hiii : type_of% @leaf_knapowski_lemma_iii_near_1129) :
    ∃ c₉ c₀ K : ℝ, 0 < c₉ ∧ 0 < c₀ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
      ∀ ρ : ℂ, ρ ≠ (β₁ : ℂ) → fKnap1129 χ₁ χ (1 - β₁) ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
      0 < lamKnap1129 m ρ → ∀ α c₁₂ : ℝ, 0 < c₁₂ →
        ∃ r : ℕ, c₁₂ * lamKnap1129 m ρ ≤ r ∧ (r : ℝ) ≤ (c₁₂ + c₉) * lamKnap1129 m ρ ∧
          (c₉ / (23 * (c₁₂ + c₉))) ^ (c₉ * lamKnap1129 m ρ) ≤
            ‖zeroSumKnap1129 χ₁ χ β₁ α ρ (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ) r‖ := by
  obtain ⟨c₉, c₀, K, h9, h0, h⟩ := hiii
  refine ⟨c₉, c₀, K, h9, h0, ?_⟩
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ hne hf hre hre1 hlam α c₁₂ h12
  obtain ⟨hfin, hord, hcount⟩ := h m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ hne hf hre hre1
  set S := zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ with hS
  set F := hfin.toFinset with hF
  set w : ℂ → ℕ := fun z => analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z with hw
  have hρS : ρ ∈ S := by
    refine ⟨⟨hne, by linarith, hf⟩, ?_, by linarith, by linarith⟩
    simp only [sub_self, abs_zero]
    linarith
  have hρF : ρ ∈ F := by rw [hF, Set.Finite.mem_toFinset]; exact hρS
  have haρ : aKnap1129 α ρ ρ = 1 := by simp [aKnap1129]
  have hsumF : ∀ r : ℕ, zeroSumKnap1129 χ₁ χ β₁ α ρ S r =
      ∑ z ∈ F, (w z : ℂ) * aKnap1129 α ρ z ^ r := by
    intro r
    unfold zeroSumKnap1129
    rw [tsum_eq_sum (s := F)]
    · apply Finset.sum_congr rfl
      intro z hz
      rw [hF, Set.Finite.mem_toFinset] at hz
      rw [Set.indicator_of_mem hz]
    · intro z hz
      rw [hF, Set.Finite.mem_toFinset] at hz
      exact Set.indicator_of_notMem hz _
  have hN : ((∑ z ∈ F, w z : ℕ) : ℝ) ≤ c₉ * lamKnap1129 m ρ := by
    rw [Nat.cast_sum]
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hcount
    exact hcount
  obtain ⟨κ, h1, h2, h3⟩ := turan_weighted1129 hT F w (aKnap1129 α ρ) hρF hord
    (by rw [haρ, norm_one]) (c₁₂ * lamKnap1129 m ρ) (c₉ * lamKnap1129 m ρ)
    (by positivity) hN
  refine ⟨κ, h1, by linarith, ?_⟩
  have e : c₉ * lamKnap1129 m ρ / (23 * (c₁₂ * lamKnap1129 m ρ + c₉ * lamKnap1129 m ρ)) =
      c₉ / (23 * (c₁₂ + c₉)) := by
    field_simp
  rw [e] at h3
  rw [hsumF]
  exact h3

/-- Knapowski 1962 page 175, between (6.1) and (6.2): "fixing now `α`
numerically". Given `c₂₄`, `c₂₅` independent of `α`, there is `α > 1` with
`c₂₄ λ'/α^r < e^(-c₂₅ λ')/2` for all `λ' ≥ c₈` and `r ≥ c₁₂ λ'`. The print
asks `e^(-c₂₅λ') - c₂₄ e^(-λ'(c₁₂ log α - 1)) > e^(-2c₂₅λ')`; the factor
`1/2` here serves the same purpose and is absorbed in `c₂₉`. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem alpha_choice1129 {c₈ c₁₂ c₂₄ c₂₅ : ℝ} (h8 : 0 < c₈) (h12 : 0 < c₁₂)
    (h24 : 0 ≤ c₂₄) (h25 : 0 < c₂₅) :
    ∃ α : ℝ, 1 < α ∧ ∀ x : ℝ, c₈ ≤ x → ∀ r : ℕ, c₁₂ * x ≤ r →
      c₂₄ * x / α ^ r < Real.exp (-(c₂₅ * x)) / 2 := by
  set D := |Real.log (2 * c₂₄ + 1)| / c₈ with hD
  set L := (c₂₅ + 1 + D) / c₁₂ with hL
  have hD0 : 0 ≤ D := div_nonneg (abs_nonneg _) h8.le
  have hL0 : 0 < L := div_pos (by linarith) h12
  refine ⟨Real.exp L, by simpa using Real.exp_lt_exp.2 hL0, ?_⟩
  intro x hx r hr
  have hx0 : 0 < x := lt_of_lt_of_le h8 hx
  have hαr : Real.exp L ^ r = Real.exp (r * L) := (Real.exp_nat_mul L r).symm
  have hpos : 0 < Real.exp L ^ r := by positivity
  rw [div_lt_iff₀ hpos, hαr]
  have hrL : (c₂₅ + 1 + D) * x ≤ r * L := by
    have : (c₂₅ + 1 + D) * x = (c₁₂ * x) * L := by
      rw [hL]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right hr hL0.le
  have hDx : Real.log (2 * c₂₄ + 1) ≤ D * x := by
    have h1 : D * c₈ = |Real.log (2 * c₂₄ + 1)| := by rw [hD]; field_simp
    have h2 : D * c₈ ≤ D * x := mul_le_mul_of_nonneg_left hx hD0
    linarith [le_abs_self (Real.log (2 * c₂₄ + 1))]
  have hE1 : 2 * c₂₄ + 1 ≤ Real.exp (D * x) := by
    have := Real.exp_le_exp.2 hDx
    rwa [Real.exp_log (by linarith)] at this
  have hE2 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have hE3 : Real.exp ((c₂₅ + 1 + D) * x) ≤ Real.exp (r * L) := Real.exp_le_exp.2 hrL
  have hsplit : Real.exp ((c₂₅ + 1 + D) * x) =
      Real.exp (c₂₅ * x) * (Real.exp x * Real.exp (D * x)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hcancel : Real.exp (-(c₂₅ * x)) * Real.exp (c₂₅ * x) = 1 := by
    rw [← Real.exp_add]; simp
  have hprod : 2 * c₂₄ * x < Real.exp x * Real.exp (D * x) := by
    have hex : 0 ≤ Real.exp x := (Real.exp_pos _).le
    nlinarith
  have hfin : Real.exp (-(c₂₅ * x)) / 2 * Real.exp ((c₂₅ + 1 + D) * x) =
      Real.exp x * Real.exp (D * x) / 2 := by
    rw [hsplit]
    have : Real.exp (-(c₂₅ * x)) / 2 * (Real.exp (c₂₅ * x) * (Real.exp x * Real.exp (D * x))) =
        (Real.exp (-(c₂₅ * x)) * Real.exp (c₂₅ * x)) * (Real.exp x * Real.exp (D * x)) / 2 := by
      ring
    rw [this, hcancel, one_mul]
  have hmono : Real.exp (-(c₂₅ * x)) / 2 * Real.exp ((c₂₅ + 1 + D) * x) ≤
      Real.exp (-(c₂₅ * x)) / 2 * Real.exp (r * L) :=
    mul_le_mul_of_nonneg_left hE3 (by positivity)
  linarith

/-- The range (1.2) with a smaller constant implies it with a larger one,
once `log m > 0`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem range_mono1129 {c c' L β : ℝ} (hc : c' ≤ c) (hL : 0 < L) (h : 1 - c' / L < β) :
    1 - c / L < β := by
  have : c' / L ≤ c / L := div_le_div_of_nonneg_right hc hL.le
  linarith

/-- Assembly: the coarse LEAF `leaf_knapowski_sections3to6_1129` from lemma (ii)
through `leaf_principal_zero_free1129`, Turan, the four LEAFs of this file,
and the elementary steps (5.1), (6.1), (6.2), (6.3) proved here. PROVED,
CONDITIONAL ON those LEAFs.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_sections3to6_of_split1129
    (hprin : type_of% @leaf_principal_zero_free1129)
    (hT : type_of% @leaf_turan_second_main1129)
    (h36 : type_of% @leaf_knapowski_display36_1129)
    (h42 : type_of% @leaf_knapowski_display41_42_1129)
    (hfar : type_of% @leaf_knapowski_display51_far_1129)
    (hiii : type_of% @leaf_knapowski_lemma_iii_near_1129) :
    type_of% @leaf_knapowski_sections3to6_1129 := by
  obtain ⟨c₀₂, c₈, hc₀₂, hc₈, hII⟩ := lemma_ii_of_principal1129 hprin
  obtain ⟨c₉, c₀₃, K₃, hc₉, hc₀₃, h61⟩ := display61_1129 hT hiii
  set c₈' := min c₈ (1 / 2) with hc₈'
  have hc₈'0 : 0 < c₈' := lt_min hc₈ (by norm_num)
  have hc₈'1 : c₈' ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hc₈'8 : c₈' ≤ c₈ := min_le_left _ _
  set c₁₂ := 12 / c₈' with hc₁₂
  have h12 : 12 ≤ c₁₂ := by rw [hc₁₂, le_div_iff₀ hc₈'0]; nlinarith
  set c₁₃ := c₁₂ + c₉ with hc₁₃
  have h1213 : c₁₂ ≤ c₁₃ := by linarith
  obtain ⟨c₂₃, hc₂₃, hfar'⟩ := hfar c₁₂ c₁₃ h12 h1213
  set c₂₄ := c₂₃ + 1 / c₈ with hc₂₄
  have h24 : 0 ≤ c₂₄ := by positivity
  set base := c₉ / (23 * c₁₃) with hbase
  have hbase0 : 0 < base := by positivity
  have hbase1 : base < 1 := by
    rw [hbase, div_lt_one (by positivity)]; linarith
  set c₂₅ := -(c₉ * Real.log base) with hc₂₅
  have h25 : 0 < c₂₅ := by
    have := Real.log_neg hbase0 hbase1
    rw [hc₂₅]; nlinarith
  obtain ⟨α, hα, hαc⟩ := alpha_choice1129 hc₈ (by linarith : (0:ℝ) < c₁₂) h24 h25
  obtain ⟨c₀₄, K₄, hc₀₄, h42'⟩ := h42 c₁₂ α h12 hα
  obtain ⟨c₀₅, K₅, hc₀₅, hfar''⟩ := hfar' α hα
  have h6 : 0 < 6 * c₁₃ := by linarith
  have hlog6 : 0 ≤ Real.log (6 * c₁₃) := Real.log_nonneg (by linarith)
  refine ⟨α, min (min c₀₂ c₀₃) (min c₀₄ c₀₅), α * c₁₂, 3 * α * c₁₃,
    c₂₅ + (3 * α * c₁₃ + 1) + Real.log (6 * c₁₃) / c₈,
    max (max K₃ K₄) (max K₅ 3), hα, ?_, by nlinarith, by nlinarith, by positivity, ?_⟩
  · exact lt_min (lt_min hc₀₂ hc₀₃) (lt_min hc₀₄ hc₀₅)
  intro m hm0 χ₁ χ β₁ hK hβ hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf ρ' hne' hf' hβ' hγ hfree
  have hm3 : (3 : ℝ) ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK
  have hlogm : 0 < Real.log m := Real.log_pos (by linarith)
  have hmin1 := min_le_left (min c₀₂ c₀₃) (min c₀₄ c₀₅)
  have hmin2 := min_le_right (min c₀₂ c₀₃) (min c₀₄ c₀₅)
  have hβ2 : 1 - c₀₂ / Real.log m < β₁ :=
    range_mono1129 (hmin1.trans (min_le_left _ _)) hlogm hβ
  have hβ3 : 1 - c₀₃ / Real.log m < β₁ :=
    range_mono1129 (hmin1.trans (min_le_right _ _)) hlogm hβ
  have hβ4 : 1 - c₀₄ / Real.log m < β₁ :=
    range_mono1129 (hmin2.trans (min_le_left _ _)) hlogm hβ
  have hβ5 : 1 - c₀₅ / Real.log m < β₁ :=
    range_mono1129 (hmin2.trans (min_le_right _ _)) hlogm hβ
  have hK3 : K₃ ≤ (m : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK4 : K₄ ≤ (m : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK5 : K₅ ≤ (m : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK
  have hre' : 1 / 2 ≤ ρ'.re := hre.trans hβ'
  -- lemma (ii) at ρ'
  have hlam := hII m hm0 χ₁ χ β₁ hβ2 hβ1 hχ₁ hquad hz hχ ρ' hre' hne' hf'
  set lam := lamKnap1129 m ρ' with hlamdef
  have hlam' : c₈ ≤ lam := hlam
  have hX : (1 : ℝ) ≤ m * (1 + |ρ'.im|) := by nlinarith [abs_nonneg ρ'.im]
  have hLX : 0 ≤ Real.log (m * (1 + |ρ'.im|)) := Real.log_nonneg hX
  have hre1 : ρ'.re < 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    have : (1 - ρ'.re) * Real.log (m * (1 + |ρ'.im|)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hLX
    have : lam ≤ 0 := this
    linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le hc₈ hlam'
  refine ⟨hre1.le, ?_⟩
  -- (6.1)
  obtain ⟨r, hr1, hr2, hS⟩ := h61 m hm0 χ₁ χ β₁ hK3 hβ3 hβ1 hχ₁ hquad hz hχ ρ' hne' hf'
    hre' hre1 hlam0 α c₁₂ (by linarith)
  have hr12 : (12 : ℝ) ≤ r := by
    have : 12 ≤ c₁₂ * lam := by
      have e : c₁₂ * c₈' = 12 := by rw [hc₁₂]; field_simp
      have : c₁₂ * c₈' ≤ c₁₂ * lam :=
        mul_le_mul_of_nonneg_left (hc₈'8.trans hlam') (by linarith)
      linarith
    linarith
  have hr12n : 12 ≤ r := by exact_mod_cast hr12
  have hbexp : base ^ (c₉ * lam) = Real.exp (-(c₂₅ * lam)) := by
    rw [Real.rpow_def_of_pos hbase0, hc₂₅]; ring_nf
  have hS' : Real.exp (-(c₂₅ * lam)) ≤
      ‖zeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ') r‖ := by
    rw [← hbexp]; exact hS
  -- (4.2) and the far zeros give (5.1)
  obtain ⟨hsum, h42i⟩ := h42' m hm0 χ₁ χ β₁ hK4 hβ4 hβ1 hχ₁ hquad hz hχ ρ' hne' hf' hre' hre1
    r hr12n hr1
  have hfari := hfar'' m hm0 χ₁ χ β₁ hK5 hβ5 hβ1 hχ₁ hquad hz hχ ρ₀ hre hne hf ρ' hne' hf'
    hβ' hre1 hγ hfree r hr12n hr1 hr2
  set g : ℂ → ℂ := fun z =>
    (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℂ) * aKnap1129 α ρ' z ^ r with hgdef
  have hg : (fun z => ‖g z‖) = fun z =>
      (analyticOrderNatAt (fKnap1129 χ₁ χ (1 - β₁)) z : ℝ) * ‖aKnap1129 α ρ' z‖ ^ r := by
    funext z; simp [g, norm_pow]
  have hsplit := display51_split1129 (zerosKnap1129 χ₁ χ β₁) (nearQKnap1129 ρ') g
    (by rw [hg]; exact hsum)
  rw [hg] at hsplit
  have hJ1 : ‖zeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁ ∩ nearQKnap1129 ρ') r‖ -
      absZeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁ \ nearQKnap1129 ρ') r ≤
      ‖zeroSumKnap1129 χ₁ χ β₁ α ρ' (zerosKnap1129 χ₁ χ β₁) r‖ := hsplit
  have hP : 0 < α ^ r := by positivity
  have hone : 1 / α ^ r ≤ (lam / c₈) / α ^ r :=
    div_le_div_of_nonneg_right (by rw [le_div_iff₀ hc₈]; linarith) hP.le
  have hc24e : c₂₄ * lam / α ^ r = c₂₃ * lam / α ^ r + (lam / c₈) / α ^ r := by
    rw [hc₂₄]; field_simp
  have hαi := hαc lam hlam' r hr1
  have hJlow : Real.exp (-(c₂₅ * lam)) / 2 < ‖JrKnap1129 χ₁ χ (1 - β₁) α ρ' r‖ := by
    linarith
  -- (3.6)
  have hJup := h36 c₁₂ c₁₃ α (by linarith) h1213 hα m hm0 χ₁ χ β₁ hβ1 hquad hχ ρ' hre' hre1
    r (by omega) hr1 hr2
  -- (6.2) and (3.6) give (6.3)
  set Sp := primePowSum1129 χ₁ (1 - β₁) (α * c₁₂) (3 * α * c₁₃) (m * (1 + |ρ'.im|))
  set E1 := Real.exp (-(c₂₅ * lam))
  set E2 := Real.exp ((3 * α * c₁₃ + 1) * lam)
  set E3 := Real.exp (Real.log (6 * c₁₃) / c₈ * lam)
  have hE1 : 0 < E1 := Real.exp_pos _
  have hE2 : 0 < E2 := Real.exp_pos _
  have hE3 : 6 * c₁₃ ≤ E3 := by
    have h1 : Real.log (6 * c₁₃) ≤ Real.log (6 * c₁₃) / c₈ * lam := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₈]
      exact mul_le_mul_of_nonneg_left hlam' hlog6
    have := Real.exp_le_exp.2 h1
    rwa [Real.exp_log h6] at this
  have hkey : Real.exp (-((c₂₅ + (3 * α * c₁₃ + 1) + Real.log (6 * c₁₃) / c₈) * lam)) *
      (E2 * E3) = E1 := by
    simp only [E1, E2, E3]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hSp : 0 < Sp := by
    by_contra hcon
    rw [not_lt] at hcon
    have : 3 * c₁₃ * E2 * Sp ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hE2.le) hcon
    linarith
  have hlt : E1 < E3 * E2 * Sp := by
    have h0 : 0 ≤ E2 * Sp := mul_nonneg hE2.le hSp.le
    have h1 : 6 * c₁₃ * (E2 * Sp) ≤ E3 * (E2 * Sp) := mul_le_mul_of_nonneg_right hE3 h0
    have h2 : 2 * (3 * c₁₃ * E2 * Sp) = 6 * c₁₃ * (E2 * Sp) := by ring
    have h3 : E3 * (E2 * Sp) = E3 * E2 * Sp := by ring
    linarith
  have hfinal : Real.exp (-((c₂₅ + (3 * α * c₁₃ + 1) + Real.log (6 * c₁₃) / c₈) * lam)) *
      (E2 * E3) < Sp * (E2 * E3) := by
    rw [hkey]; linarith
  have hE23 : 0 < E2 * E3 := by positivity
  have := lt_of_mul_lt_mul_right hfinal hE23.le
  exact this

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec36Split1129
