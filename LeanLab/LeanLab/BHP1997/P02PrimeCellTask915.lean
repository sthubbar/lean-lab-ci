/-
P0069 page 33. Prove2Me design for the lower affine prime cell density.
The principal main term uses the section approached from below. The reference
window ends at x. A separate estimate handles the nonprincipal characters.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P02_buchstab

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter MeasureTheory
open Decomp312c
open scoped BigOperators

/-- P0069 page 33. A cell whose minimum exponents sum above one has no
contributing tuples at indices at most x. -/
theorem primeCellCount_zero_of_exponent_sum_gt_one {r : ℕ} {δ x : ℝ}
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) (hx : 1 < x)
    (hδ : 1 < (r : ℝ) * δ) {k : ℕ} (hk : (k : ℝ) ≤ x) :
    primeCellCount r δ rows x k = 0 := by
  unfold primeCellCount
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨hprod, hp, -⟩
  have hk0 : 0 < (k : ℝ) := by
    rw [← hprod, Nat.cast_prod]
    exact Finset.prod_pos fun i _ => by exact_mod_cast (hp i).1.pos
  have hlog : Real.log (k : ℝ) = ∑ i, Real.log (p i : ℝ) := by
    rw [← hprod, Nat.cast_prod, Real.log_prod]
    intro i _
    exact_mod_cast (hp i).1.ne_zero
  have hsum : (r : ℝ) * δ ≤ ∑ i, Real.log (p i : ℝ) / Real.log x := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hp i).2)
  rw [← Finset.sum_div, ← hlog] at hsum
  have hratio : Real.log (k : ℝ) / Real.log x ≤ 1 :=
    (div_le_iff₀ (Real.log_pos hx)).2 (by simpa only [one_mul] using Real.log_le_log hk0 hk)
  exact (not_le_of_gt hδ) (hsum.trans hratio)

/-- P0069 page 33. The principal mass of an affine prime cell in prime
coordinates. Approach the section of total exponent one from below to match I1.
The empty tuple has zero mass because its product is one. -/
noncomputable def cellMass (r : ℕ) (δ : ℝ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) : ℝ :=
  match r with
  | 0 => 0
  | d + 1 =>
    ∫ a in {a : Fin d → ℝ | ∃ η : ℝ, 0 < η ∧ ∀ u : ℝ, 0 < u → u < η →
        let α := Fin.snoc (α := fun _ => ℝ) a (1 - (∑ i, a i) - u)
        (∀ i, δ ≤ α i) ∧ (∀ row ∈ rows,
          let value := ∑ i, row.1 i * α i
          if row.2.2 then value < row.2.1 else value ≤ row.2.1)},
      max 0 (1 / ((∏ i, a i) * (1 - ∑ i, a i)))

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
  sorry

/-- LEAF: EASY. Baker, Harman and Pintz, page 33. The modulus is below the smallest
prime in a contributing tuple. The principal character gives the unweighted
average. Use primeCellCount_eq_zero and ZMod.isUnit_iff_coprime. -/
theorem leaf_cell_principal_character (r : ℕ) {δ x : ℝ}
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) (hx : 1 < x)
    (q : ℕ) (hq : 1 ≤ q) (hsmall : (q : ℝ) < x ^ δ) :
    referenceAverage (primeCellCount r δ rows) x (1 : DirichletCharacter ℂ q) =
      (((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x : ℝ) : ℂ) := by
  sorry

/-- LEAF: MEDIUM. Baker, Harman and Pintz, page 33. Cancel the character over
one terminal prime interval above the fixed power cutoff. The relative width
and the logarithmic factor allow for the later sum over the preceding primes.
Use t131_thetaChi_delta_bound and t131_abel_bound from P02PrimeDensity. -/
theorem leaf_terminal_prime_interval_cancel {δ : ℝ} (hδ : 0 < δ)
    (r : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ m n : ℕ, m < n → x ^ δ ≤ ((m + 1 : ℕ) : ℝ) → (n : ℝ) ≤ x →
        ‖∑ p ∈ (Finset.Ioc m n).filter (fun p => p.Prime), χ (p : ZMod q)‖ ≤
          (C * (referenceWidth x / x) * Real.log x ^ (-A) /
            (1 + Real.log x) ^ r) * (n : ℝ) := by
  sorry

/-- LEAF: MEDIUM. Baker, Harman and Pintz, page 33. Fix all but the final prime coordinate.
The bottom exponent, the product window and each affine row cut out an interval
in the final coordinate. Sum the interval errors using the harmonic bound on each
preceding coordinate. Use Fin.snoc, Finset.sum_fiberwise and
harmonic_floor_le_one_add_log to compare the finite sums. -/
theorem leaf_cell_average_from_terminal_intervals (r : ℕ) {δ x : ℝ}
    (hδ : 0 < δ) (rows : List ((Fin r → ℝ) × ℝ × Bool)) (hx : 4 ≤ x)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {M : ℝ} (hM : 0 ≤ M)
    (hinterval : ∀ m n : ℕ, m < n → x ^ δ ≤ ((m + 1 : ℕ) : ℝ) → (n : ℝ) ≤ x →
      ‖∑ p ∈ (Finset.Ioc m n).filter (fun p => p.Prime), χ (p : ZMod q)‖ ≤
        M * (n : ℝ)) :
    ‖referenceAverage (primeCellCount r δ rows) x χ‖ ≤
      M * x * (1 + Real.log x) ^ r / referenceWidth x := by
  sorry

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
