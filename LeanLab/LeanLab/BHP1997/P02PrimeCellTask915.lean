/-
P0069 page 33. Prove2Me design for the lower affine prime cell density.
The principal main term uses the section approached from below. The reference
window ends at x. A separate estimate handles the nonprincipal characters.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P02_buchstab
import LeanLab.BHP1997.SPLIT_leaf_cell_principal_asymptotic

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter MeasureTheory
open Decomp312c
open scoped BigOperators

/-- LEAF: CITED. P0069 page 33. Principal reference asymptotic for one affine
prime cell. The paper states the Buchstab integral calculation for the selected
regions. This is its lab form in prime coordinates. It needs prime sum to integral
comparison on the left section. DOI 10.1017/CBO9780511526091.004. -/
theorem leaf_cell_principal_asymptotic (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x -
        cellMass r δ rows / Real.log x| ≤ C * Real.log x ^ (-A) := by
  exact leaf_cell_principal_asymptotic_split r hδ rows

/-- P0069 page 33. The four leaf estimates give the reference density with
the specified principal mass. CONDITIONAL on those leaves. -/
theorem cellMass_reference_density (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ReferenceDensity (cellMass r δ rows) (primeCellCount r δ rows) := by
  intro A hA
  obtain ⟨Cp, Xp, hp⟩ := leaf_cell_principal_asymptotic r hδ rows A hA
  obtain ⟨Cn, Xn, hCn, hn⟩ := leaf_terminal_prime_interval_cancel hδ r A hA
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.log x ^ A < x ^ δ := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop A hδ).bound
      (show (0 : ℝ) < 1 / 2 by norm_num), eventually_gt_atTop (1 : ℝ)]
      with x hb hx
    have hL := (Real.log_pos hx).le
    have hx0 : 0 < x := by linarith
    have hr := Real.rpow_pos_of_pos hx0 δ
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
      Real.norm_of_nonneg hr.le] at hb
    linarith
  obtain ⟨Xq, hXq⟩ := eventually_atTop.mp hsmall
  refine ⟨max Cp Cn, max (max Xp Xn) (max Xq 4), ?_⟩
  intro x hx q hq hqlog χ
  have hxP : Xp ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hxN : Xn ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hxQ : Xq ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx4 : 4 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx1 : 1 < x := by linarith
  have hL := Real.log_pos hx1
  have hpow := Real.rpow_nonneg hL.le (-A)
  by_cases hχ : χ = 1
  · subst χ
    rw [leaf_cell_principal_character r rows hx1 q hq (hqlog.trans_lt (hXq x hxQ)),
      show Thm2.delta (1 : DirichletCharacter ℂ q) = 1 by simp [Thm2.delta],
      one_mul, ← Complex.ofReal_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact (hp x hxP).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  · let M := Cn * (referenceWidth x / x) * Real.log x ^ (-A) /
        (1 + Real.log x) ^ r
    have hY : 0 < referenceWidth x := by
      unfold referenceWidth
      positivity
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hbound := leaf_cell_average_from_terminal_intervals r hδ rows hx4 χ hM
      (hn x hxN q hq hqlog χ hχ)
    have hden : (1 + Real.log x) ^ r ≠ 0 := by positivity
    have hx0 : x ≠ 0 := by linarith
    have heq : M * x * (1 + Real.log x) ^ r / referenceWidth x =
        Cn * Real.log x ^ (-A) := by
      dsimp [M]
      field_simp
    rw [heq] at hbound
    simpa only [Thm2.delta, ite_eq_right hχ, zero_mul, zero_div, sub_zero] using
      hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)

/-- P0069 page 33. The exact prime cell reference density statement from job
P02. CONDITIONAL on the four design leaves. -/
theorem leaf_prime_cell_reference_density_split (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount r δ rows) := by
  refine ⟨cellMass r δ rows, ?_, cellMass_reference_density r hδ rows⟩
  cases r with
  | zero => simp [cellMass]
  | succ d =>
    unfold cellMass
    exact integral_nonneg fun _ => le_max_left _ _

end LeanLab.BHP1997.P02Buchstab.Task915
