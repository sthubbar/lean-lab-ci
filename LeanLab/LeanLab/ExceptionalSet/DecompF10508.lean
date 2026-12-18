import LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129
import LeanLab.ExceptionalSet.SPLIT_SPLIT_short_sums_exceptional1129_825

/-- Gallagher 1970 page 336 displays 26 and 27, Knapowski 1962 page 169 display 2.1,
split into leaves for FREE-nv-6 task10508. The parent target is
`leaf_deuring_heilbronn_gallagher27_1129` in `SPLIT_short_sums_exceptional1129.lean`.
The open step is Knapowski display 2.1 (`h21`), feeding
`leaf_native_region_of_display21825` → `leaf_height_of_knapowski_region825` →
`leaf_repulsion_of_single_modulus825` → the full statement.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129

open Real Finset Complex DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.ShortSumsSplit825

/-- LEAF 1: Knapowski 1962 page 169 display 2.1, the open hypothesis h21 for the
product f. States that given constants c₀ c₆ c₇ K, every competing zero ρ₀ in the
closed native region of the product χ·χ₁ satisfies an exponential gap bound.
This is the remaining open step (sorry'd) feeding `leaf_native_region_of_display21825`. -/
theorem leaf_knapowski_display21_h21_F10508 :
    ∃ c₀ c₆ c₇ K : ℝ, 0 < c₀ ∧ 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
        ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
          χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
          c₆ * Real.exp (-(c₇ * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
            (1 - β₁) * Real.log (m * (1 + |ρ₀.im|)) := by sorry

/-- LEAF 2: h21 implies the native region statement of `leaf_native_region_of_display21825`.
Gallagher 1970 page 336 displays 26 to 28 and Knapowski 1962 page 169 displays
1.3, 2.1 and 2.2. PROVED by `exact leaf_native_region_of_display21825`. -/
theorem leaf_native_region_from_h21_F10508
    (h21 : ∃ c₀ c₆ c₇ K : ℝ, 0 < c₀ ∧ 0 < c₆ ∧ 0 < c₇ ∧
      ∀ (m : ℕ) (_ : NeZero m) (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ),
        K ≤ (m : ℝ) → 1 - c₀ / Real.log m < β₁ → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
        χ₁.LFunction (β₁ : ℂ) = 0 → χ ≠ 1 →
          ∀ ρ₀ : ℂ, 1 / 2 ≤ ρ₀.re → ρ₀ ≠ (β₁ : ℂ) →
            χ.LFunction ρ₀ * (χ * χ₁).LFunction (ρ₀ + ((1 - β₁ : ℝ) : ℂ)) = 0 →
            c₆ * Real.exp (-(c₇ * ((1 - ρ₀.re) * Real.log (m * (1 + |ρ₀.im|))))) <
              (1 - β₁) * Real.log (m * (1 + |ρ₀.im|))) :
    ∃ d c : ℝ, ∃ M : ℕ, 0 < d ∧ 0 < c ∧
      ∀ (m : ℕ) (_ : NeZero m), 3 ≤ m → M ≤ m → ∀ (X Y : DirichletCharacter ℂ m),
        X ≠ 1 → X ^ 2 = 1 → ∀ β : ℝ, 1 - d / Real.log m ≤ β → β < 1 →
        X.LFunction β = 0 → ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 → ρ ≠ (β : ℂ) →
        let g := Real.log ((m : ℝ) * (1 + |ρ.im|))
        (1 - β) * g ≤ d → 1 - c / g * Real.log (d * Real.exp 1 / ((1 - β) * g)) ≤ ρ.re →
        Y.LFunction ρ ≠ 0 := by
  exact leaf_native_region_of_display21825 h21

/-- LEAF 3: the native region statement implies the hcore statement of
`leaf_height_of_knapowski_region825`. Knapowski 1962 pages 168 and 169, Theorem II
and domain 1.3. PROVED by `exact leaf_height_of_knapowski_region825`. -/
theorem leaf_height_region_to_hcore_F10508
    (hregion : ∃ d c : ℝ, ∃ M : ℕ, 0 < d ∧ 0 < c ∧
      ∀ (m : ℕ) (_ : NeZero m), 3 ≤ m → M ≤ m → ∀ (X Y : DirichletCharacter ℂ m),
        X ≠ 1 → X ^ 2 = 1 → ∀ β : ℝ, 1 - d / Real.log m ≤ β → β < 1 →
        X.LFunction β = 0 → ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 → ρ ≠ (β : ℂ) →
        let g := Real.log ((m : ℝ) * (1 + |ρ.im|))
        (1 - β) * g ≤ d → 1 - c / g * Real.log (d * Real.exp 1 / ((1 - β) * g)) ≤ ρ.re →
        Y.LFunction ρ ≠ 0) :
    ∃ d A K : ℝ, 0 < d ∧ 0 < A ∧ 0 < K ∧
      ∀ H : ℝ, 2 ≤ H → ∀ (m : ℕ) (_ : NeZero m) (X Y : DirichletCharacter ℂ m),
        (m : ℝ) ≤ H → X ≠ 1 → X ^ 2 = 1 → ∀ β : ℝ,
        1 - d / Real.log H < β → β < 1 → X.LFunction β = 0 →
        ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 → |ρ.im| ≤ H → ρ ≠ (β : ℂ) →
        Y.LFunction ρ = 0 →
        A * Real.exp (-(K * (1 - ρ.re) * Real.log H)) ≤ (1 - β) * Real.log H := by
  exact leaf_height_of_knapowski_region825 hregion

/-- LEAF 4: hcore implies the full Deuring–Heilbronn repulsion statement of
`leaf_deuring_heilbronn_gallagher27_1129`. Gallagher 1970 page 336 displays 26
and 27. PROVED by `exact leaf_repulsion_of_single_modulus825`. -/
theorem leaf_hcore_to_repulsion_F10508
    (hcore : ∃ d A K : ℝ, 0 < d ∧ 0 < A ∧ 0 < K ∧
      ∀ H : ℝ, 2 ≤ H → ∀ (m : ℕ) (_ : NeZero m) (X Y : DirichletCharacter ℂ m),
        (m : ℝ) ≤ H → X ≠ 1 → X ^ 2 = 1 → ∀ β : ℝ,
        1 - d / Real.log H < β → β < 1 → X.LFunction β = 0 →
        ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ.re < 1 → |ρ.im| ≤ H → ρ ≠ (β : ℂ) →
        Y.LFunction ρ = 0 →
        A * Real.exp (-(K * (1 - ρ.re) * Real.log H)) ≤ (1 - β) * Real.log H) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      (r : ℝ) ≤ T → χ.IsPrimitive → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        mult χ (β : ℂ) = 1 ∧
        ∀ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q), (q : ℝ) ≤ T →
          ψ.IsPrimitive → ∀ ρ : ℂ, ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
            ¬ (q = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)) →
            ρ.re ≤ 1 - c₂ / Real.log T *
              Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)) := by
  exact leaf_repulsion_of_single_modulus825 hcore

/-- ASSEMBLY: Gallagher 1970 page 336 displays 26 and 27, the full Deuring–Heilbronn
repulsion statement `leaf_deuring_heilbronn_gallagher27_1129`, proved from the four
LEAFs above with NO sorry. LEAF 1 is Knapowski display 2.1 h21; LEAFs 2-4 are the
implications via `leaf_native_region_of_display21825`,
`leaf_height_of_knapowski_region825` and `leaf_repulsion_of_single_modulus825`. -/
theorem leaf_deuring_heilbronn_gallagher27_1129_F10508 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ T : ℝ, 2 ≤ T → ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      (r : ℝ) ≤ T → χ.IsPrimitive → χ ≠ 1 → 1 - c₁ / Real.log T < β → β < 1 →
      χ.LFunction (β : ℂ) = 0 →
        mult χ (β : ℂ) = 1 ∧
        ∀ (q : ℕ) (_ : NeZero q) (ψ : DirichletCharacter ℂ q), (q : ℝ) ≤ T →
          ψ.IsPrimitive → ∀ ρ : ℂ, ψ.LFunction ρ = 0 → |ρ.im| ≤ T →
            ¬ (q = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)) →
            ρ.re ≤ 1 - c₂ / Real.log T *
              Real.log (Real.exp 1 * c₁ / ((1 - β) * Real.log T)) := by
  obtain ⟨c₀ c₆ c₇ K, hc₀ hc₆ hc₇ hK h21⟩ := leaf_knapowski_display21_h21_F10508
  obtain ⟨d c M, hd hc hM hregion⟩ :=
    leaf_native_region_from_h21_F10508 ⟨c₀ c₆ c₇ K, hc₀ hc₆ hc₇ hK h21⟩
  obtain ⟨d' A K', hd' hA hK' hcore⟩ :=
    leaf_height_region_to_hcore_F10508 ⟨d c M, hd hc hM hregion⟩
  exact leaf_hcore_to_repulsion_F10508 ⟨d' A K', hd' hA hK' hcore⟩
