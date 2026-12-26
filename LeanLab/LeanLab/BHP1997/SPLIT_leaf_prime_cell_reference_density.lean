/-
Split of the prime cell reference density leaf in
`LeanLab.BHP1997.SPLIT_P02_buchstab`. The cell count is split by its number of prime
coordinates and by the principal or nonprincipal character. The zero-coordinate case is
proved directly. Four open leaves cover one prime coordinate and at least two prime
coordinates, each for principal and nonprincipal characters. The assembly combines the
two character bounds by taking the maximum of their constants and uses that the density
factor of a nonprincipal character is zero.
-/
import LeanLab.BHP1997.SPLIT_P02_buchstab

namespace LeanLab.BHP1997.P02Buchstab

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open LeanLab.BHP1997.Task308
open scoped BigOperators

/-- LEAF: Step 1 of 4, the principal character bound in one prime coordinate. For a fixed
positive minimum exponent and finitely many affine row constraints on one prime, there is
a nonnegative density such that the normalized average of the one-prime cell count at the
principal character differs from that density over log x by at most a constant times any
negative power of log x, uniformly over moduli at most a power of log x and over large x. -/
theorem leaf_prime_cell_principal_dim_one
    {δ : ℝ} (hδ : 0 < δ) (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ = 1 →
          ‖referenceAverage (primeCellCount 1 δ rows) x χ -
            Thm2.delta χ * v / Real.log x‖ ≤ C * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 2 of 4, the nonprincipal character bound in one prime coordinate. For a
fixed positive minimum exponent and finitely many affine row constraints on one prime,
the normalized average of the one-prime cell count at every nonprincipal character is at
most a constant times any negative power of log x, uniformly over moduli at most a power
of log x and over large x. -/
theorem leaf_prime_cell_nonprincipal_dim_one
    {δ : ℝ} (hδ : 0 < δ) (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (primeCellCount 1 δ rows) x χ‖ ≤
          C * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 3 of 4, the principal character bound in at least two prime coordinates.
For at least two prime coordinates, a fixed positive minimum exponent and finitely many
affine row constraints, there is a nonnegative density such that the normalized average
of the multi-prime cell count at the principal character differs from that density over
log x by at most a constant times any negative power of log x, uniformly over moduli at
most a power of log x and over large x. -/
theorem leaf_prime_cell_principal_dim_ge_two
    (r : ℕ) (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ = 1 →
          ‖referenceAverage (primeCellCount r δ rows) x χ -
            Thm2.delta χ * v / Real.log x‖ ≤ C * Real.log x ^ (-A) := by
  sorry

/-- LEAF: Step 4 of 4, the nonprincipal character bound in at least two prime
coordinates. For at least two prime coordinates, a fixed positive minimum exponent and
finitely many affine row constraints, the normalized average of the multi-prime cell
count at every nonprincipal character is at most a constant times any negative power of
log x, uniformly over moduli at most a power of log x and over large x. -/
theorem leaf_prime_cell_nonprincipal_dim_ge_two
    (r : ℕ) (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (primeCellCount r δ rows) x χ‖ ≤
          C * Real.log x ^ (-A) := by
  sorry

/-- A cell with no prime coordinates vanishes away from k equal to one. PROVED. -/
private theorem primeCellCount_zero_dim_zero
    {δ : ℝ} (rows : List ((Fin 0 → ℝ) × ℝ × Bool)) (x : ℝ) {k : ℕ} (hk1 : k ≠ 1) :
    primeCellCount 0 δ rows x k = 0 := by
  unfold primeCellCount
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hcond
  rcases hcond with ⟨hprod, -, -⟩
  have h1 : (∏ i : Fin 0, p i) = 1 := by simp
  rw [h1] at hprod
  exact hk1 hprod.symm

/-- The zero-dimensional cell count has reference density zero. PROVED. -/
private theorem primeCellCount_dim_zero_referenceDensity
    {δ : ℝ} (hδ : 0 < δ) (rows : List ((Fin 0 → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount 0 δ rows) := by
  refine ⟨0, le_rfl, ?_⟩
  intro A hA
  refine ⟨0, 3, ?_⟩
  intro x hx q hq hqx χ
  have hterm : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (primeCellCount 0 δ rows x k : ℂ) * χ (k : ZMod q) = 0 := by
    intro k hk
    have hk1 : k ≠ 1 := by
      intro hk1
      have hk0 : k ≠ 0 := by omega
      have hlo := (Nat.floor_lt' hk0).mp (Finset.mem_Ioc.mp hk).1
      have hwh := referenceWidth_lt_half_x hx
      have hkreal : (k : ℝ) = 1 := by exact_mod_cast hk1
      linarith
    rw [primeCellCount_zero_dim_zero (δ := δ) rows x hk1]
    simp
  have hsum : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      (primeCellCount 0 δ rows x k : ℂ) * χ (k : ZMod q)) = 0 :=
    Finset.sum_eq_zero hterm
  unfold referenceAverage
  rw [hsum]
  simp

/-- The principal and nonprincipal character bounds combine into the full reference
density estimate by taking the larger constant and using that the density factor of a
nonprincipal character is zero. PROVED. -/
private theorem referenceDensity_of_halves (r : ℕ) {δ : ℝ}
    (rows : List ((Fin r → ℝ) × ℝ × Bool))
    (hprinc : ∃ v : ℝ, 0 ≤ v ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, χ = 1 →
          ‖referenceAverage (primeCellCount r δ rows) x χ -
            Thm2.delta χ * v / Real.log x‖ ≤ C * Real.log x ^ (-A))
    (hnon : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (primeCellCount r δ rows) x χ‖ ≤
          C * Real.log x ^ (-A)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount r δ rows) := by
  obtain ⟨v, hv0, hpb⟩ := hprinc
  refine ⟨v, hv0, ?_⟩
  intro A hA
  obtain ⟨Cp, Xp, hp⟩ := hpb A hA
  obtain ⟨Cn, Xn, hn⟩ := hnon A hA
  refine ⟨max Cp Cn, max (max Xp Xn) (Real.exp 1), ?_⟩
  intro x hx q hq hqx χ
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 ≤ x := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith only [h, hxe]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hrpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog (-A)
  have hxXp : Xp ≤ x :=
    le_trans (le_trans (le_max_left Xp Xn) (le_max_left _ _)) hx
  have hxXn : Xn ≤ x :=
    le_trans (le_trans (le_max_right Xp Xn) (le_max_left _ _)) hx
  by_cases hχ : χ = 1
  · have h := hp x hxXp q hq hqx χ hχ
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left Cp Cn) hrpow)
  · have hdelta : Thm2.delta χ = 0 := by
      simp [Thm2.delta, hχ]
    have he : referenceAverage (primeCellCount r δ rows) x χ -
        Thm2.delta χ * v / Real.log x =
        referenceAverage (primeCellCount r δ rows) x χ := by
      rw [hdelta]
      simp
    rw [he]
    have h := hn x hxXn q hq hqx χ hχ
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right Cp Cn) hrpow)

/-- The split statement: a prime cell count has a reference density. The cases are the
number of prime coordinates and the character being principal or not. PROVED from the four
open leaves and the zero-coordinate case. -/
theorem leaf_prime_cell_reference_density_split (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount r δ rows) := by
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · subst hr0
    exact primeCellCount_dim_zero_referenceDensity hδ rows
  · by_cases hr1 : r = 1
    · subst hr1
      exact referenceDensity_of_halves 1 rows
        (leaf_prime_cell_principal_dim_one hδ rows)
        (leaf_prime_cell_nonprincipal_dim_one hδ rows)
    · have hr2 : 2 ≤ r := by omega
      exact referenceDensity_of_halves r rows
        (leaf_prime_cell_principal_dim_ge_two r hr2 hδ rows)
        (leaf_prime_cell_nonprincipal_dim_ge_two r hr2 hδ rows)

end LeanLab.BHP1997.P02Buchstab
