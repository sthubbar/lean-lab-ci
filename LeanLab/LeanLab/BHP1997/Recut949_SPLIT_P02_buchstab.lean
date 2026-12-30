/-
P0069 page 33 after display 4.25. Reference density for one affine prime cell.
The principal mass comes from the section approached from below. The character
bounds use the established one-sided mass estimates and the terminal prime interval
estimate. All four leaves use the same reference window.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_cell_principal_asymptotic

namespace LeanLab.BHP1997.P02Buchstab.Recut949

open Filter MeasureTheory Decomp312c
open scoped BigOperators

/-- LEAF: EASY. P0069 page 33 after display 4.25. The left section mass is
nonnegative since its integrand is the positive part of a reciprocal product. -/
theorem leaf_mass_nonneg (r : ℕ) (δ : ℝ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) : 0 ≤ Task915.cellMass r δ rows := by
  cases r with
  | zero => simp [Task915.cellMass]
  | succ d =>
    unfold Task915.cellMass
    exact integral_nonneg fun _ => le_max_left _ _

/-- LEAF: HARD. P0069 page 33 after display 4.25. At modulus one the error is
the difference between the normalized count and the left section mass divided
by log x. Use the two established principal envelopes for the affine cell.
Reference DOI 10.1017/CBO9780511526091.004. -/
theorem leaf_modulus_one_error (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ‖referenceAverage (primeCellCount r δ rows) x (1 : DirichletCharacter ℂ 1) -
          (Task915.cellMass r δ rows : ℂ) / Real.log x‖ ≤ C * Real.log x ^ (-A) := by
  obtain ⟨C, X, hbound⟩ := Task915.leaf_cell_principal_asymptotic_split r hδ rows A hA
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (4 : ℝ)] with x hx hx4
  have hx1 : 1 < x := by linarith
  have hxδ : 1 < x ^ δ := Real.one_lt_rpow hx1 hδ
  rw [Task915.leaf_cell_principal_character r rows hx1 1 le_rfl (by simpa only [Nat.cast_one] using hxδ),
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hbound x hx

/-- LEAF: EASY. P0069 page 33 after display 4.25. The principal average at each
admissible modulus equals the average at modulus one. Eventually the modulus is
smaller than every contributing prime. -/
theorem leaf_principal_modulus_reduction (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      referenceAverage (primeCellCount r δ rows) x (1 : DirichletCharacter ℂ q) =
        referenceAverage (primeCellCount r δ rows) x (1 : DirichletCharacter ℂ 1) := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop A hδ).bound
    (show (0 : ℝ) < 1 / 2 by norm_num), eventually_gt_atTop (1 : ℝ)] with x hbound hx q hq hqx
  have hpos : 0 < x ^ δ := Real.rpow_pos_of_pos (by linarith) _
  have hsmall : Real.log x ^ A < x ^ δ := by
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_pos hx).le _),
      Real.norm_of_nonneg hpos.le] at hbound
    linarith
  have hq1 : (1 : ℝ) < x ^ δ := Real.one_lt_rpow hx hδ
  rw [Task915.leaf_cell_principal_character r rows hx q hq (hqx.trans_lt hsmall),
    Task915.leaf_cell_principal_character r rows hx 1 le_rfl (by simpa only [Nat.cast_one] using hq1)]

/-- LEAF: MEDIUM. P0069 page 33 after display 4.25. For a nonprincipal character,
the Siegel Walfisz estimate for terminal intervals cancels the last prime. Sum
over the preceding primes using the existing terminal interval comparison.
Reference DOI 10.1017/CBO9780511526091.004. -/
theorem leaf_nonprincipal_error (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (primeCellCount r δ rows) x χ‖ ≤ C * Real.log x ^ (-A) := by
  obtain ⟨C, X, hC, hinterval⟩ := Task915.leaf_terminal_prime_interval_cancel hδ r A hA
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (4 : ℝ)]
    with x hx hx4 q hq hqx χ hχ
  have hxpos : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hw : 0 < referenceWidth x := referenceWidth_pos hxpos
  let M := C * (referenceWidth x / x) * Real.log x ^ (-A) / (1 + Real.log x) ^ r
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have h := Task915.leaf_cell_average_from_terminal_intervals r hδ rows hx4 χ hM
    (hinterval x hx q hq hqx χ hχ)
  have hpow : (1 + Real.log x) ^ r ≠ 0 := by positivity
  have heq : M * x * (1 + Real.log x) ^ r / referenceWidth x = C * Real.log x ^ (-A) := by
    dsimp [M]
    field_simp
  rwa [heq] at h

/-- P0069 page 33 after display 4.25. The left section mass supplies the
reference density. The principal reduction and the nonprincipal estimate share
one threshold and one error constant for each logarithmic saving. -/
theorem leaf_prime_cell_reference_density (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∃ v : ℝ, 0 ≤ v ∧ ReferenceDensity v (primeCellCount r δ rows) := by
  refine ⟨Task915.cellMass r δ rows, leaf_mass_nonneg r δ rows, ?_⟩
  intro A hA
  obtain ⟨Cp, hp⟩ := leaf_modulus_one_error r hδ rows A hA
  obtain ⟨Cn, hn⟩ := leaf_nonprincipal_error r hδ rows A hA
  refine ⟨max Cp Cn, eventually_atTop.mp ?_⟩
  filter_upwards [hp, hn, leaf_principal_modulus_reduction r hδ rows A,
    eventually_ge_atTop (1 : ℝ)] with x hpx hnx hprincipal hx q hq hqx χ
  have hpow := Real.rpow_nonneg (Real.log_nonneg hx) (-A)
  by_cases hχ : χ = 1
  · subst χ
    rw [hprincipal q hq hqx, Thm2.delta, ite_eq_left rfl, one_mul]
    exact hpx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
  · simpa only [Thm2.delta, ite_eq_right hχ, zero_mul, zero_div, sub_zero] using
      (hnx q hq hqx χ hχ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)

end LeanLab.BHP1997.P02Buchstab.Recut949
