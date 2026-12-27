import LeanLab.KumchevLiu2007.SPLIT_P09_principal_one_width

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15.
Split of the distinct semiprime primitive energy step, job P09.
The sealed target keeps its exact statement in the sibling file
SPLIT_SPLIT_leaf_block_square_semiprime_primitive_energy_leaf_block_square_semiprime_primitive_energy.lean
and now follows from the two leaves below through the glue proved here.
The two leaves separate the two analytic mechanisms the paper invokes under
the name of Huxley type methods: cancellation of a nonprincipal primitive
character over products of two large primes in relative windows on average,
and the short interval asymptotic for such products against the smooth
integral model of page 15 at conductor one.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Set Task556a Filter Real
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 15, the coefficient of the semiprime term of f2 with the
equal-factor squares removed. -/
noncomputable def distinctSemiprimeWeight (X B ε : ℝ) (m : ℕ) : ℂ :=
  if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m

/-- P0088 page 15, the smooth model of the semiprime term of f2 after the
prime term one over log m is removed. -/
noncomputable def semiprimeModel (X B ε : ℝ) (m : ℕ) : ℂ :=
  ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)

/-- LEAF. Class HARD. P0088 page 5 hypothesis A2.2 and page 15, nonprincipal case.
CITED. For a primitive character of conductor from two to P the relative-window
energy of the distinct semiprime indicator twisted by the character saves four
powers of P. The paper attributes this to Huxley type methods: a zero density
estimate for the Dirichlet L function of the character controls the mean square
of the prime factor polynomial on the middle frequency band, the Siegel Walfisz
theorem controls the low band, and the mean value theorem for Dirichlet
polynomials controls the tail. The character is nonprincipal, so no model term
is subtracted. CONDITIONAL ON leaf_P09_nonprincipal_one_width,
leaf_P09_log_window_interior, leaf_P09_log_window_edge and
leaf_P09_high_cutoff_range. -/
theorem leaf_P09_distinct_semiprime_nonprincipal_energy (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  exact p09_nonprincipal_energy_of_one_width B ε hB hBig hε hε'

/-- LEAF. Class HARD. P0088 page 5 hypothesis A2.2 and page 15, principal case.
CITED. At conductor one the relative-window energy of the distinct semiprime
indicator minus the smooth integral model of page 15 saves four powers of P.
This is the short interval asymptotic for products of two primes with the
smaller factor above the cutoff z0, in mean square over the window position.
The paper attributes it to Huxley type methods: the zero density estimate of
Huxley for the Riemann zeta function on the middle frequency band, the prime
number theorem with a strong error term on the low band, and the mean value
theorem for Dirichlet polynomials on the tail. No character appears. CONDITIONAL ON leaf_P09_principal_one_width,
leaf_P09_log_window_interior, leaf_P09_log_window_edge and
leaf_P09_high_cutoff_range. -/
theorem leaf_P09_distinct_semiprime_principal_energy (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m - semiprimeModel X B ε m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  exact p09_principal_energy_of_one_width B ε hB hBig hε hε'

/-- LEAF. Class EASY. A primitive character of conductor at least two is not
the trivial character, since the trivial character has conductor one. -/
theorem isPrimitive_ne_one_of_two_le {q : ℕ} (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have : NeZero q := ⟨by omega⟩
  have h1 : q = 1 := hχ.symm.trans ((DirichletCharacter.eq_one_iff_conductor_eq_one).mp h)
  omega

/-- LEAF. Class EASY. Every character of level one is the trivial character,
and it takes the value one at every natural number. -/
theorem level_one_eq_one_and_apply (χ : DirichletCharacter ℂ 1) :
    χ = 1 ∧ ∀ m : ℕ, χ m = 1 := by
  have hχ : χ = 1 := by
    apply MulChar.ext
    intro a
    have ha : a = 1 := Subsingleton.elim a 1
    rw [ha, Units.val_one, map_one, map_one]
  refine ⟨hχ, fun m => ?_⟩
  rw [hχ]
  exact MulChar.one_apply (isUnit_of_subsingleton (m : ZMod 1))

/-- LEAF. Class EASY. The fourth negative power of the log power is nonnegative,
whatever the sign of the base. -/
theorem logPower_zpow_neg_four_nonneg (X B : ℝ) :
    0 ≤ (Real.log X ^ B) ^ (-4 : ℤ) := by
  rw [zpow_neg, zpow_ofNat]
  exact inv_nonneg.mpr (by positivity)

/-- P0088 page 5 hypothesis A2.2 and page 15. Assembly of the exact sealed
distinct semiprime statement from the nonprincipal and principal leaves.
A primitive character of conductor at least two is nonprincipal, so no model
is subtracted; at conductor one the character is trivial and the twisted sum is
the untwisted defect against the model. CONDITIONAL ON the two leaves above. -/
theorem leaf_block_square_distinct_semiprime_primitive_energy_P09 (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
            (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C₁, X₁, hC₁, h₁⟩ := leaf_P09_distinct_semiprime_nonprincipal_energy B ε hB hBig hε hε'
  obtain ⟨C₂, X₂, hC₂, h₂⟩ := leaf_P09_distinct_semiprime_principal_energy B ε hB hBig hε hε'
  refine ⟨C₁ + C₂, max X₁ X₂, by linarith, ?_⟩
  intro X hX W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  have hnn : 0 ≤ W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
    mul_nonneg (sq_nonneg _) (logPower_zpow_neg_four_nonneg X B)
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have hq1 : q = 1 := by omega
    subst hq1
    obtain ⟨hχ1, hval⟩ := level_one_eq_one_and_apply χ
    have hcongr : relativeSquareEnergy (windowY X ε) δ
        (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
          (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) =
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m - semiprimeModel X B ε m) := by
      apply relativeSquareEnergy_congr
      intro m _
      simp only [hval m, mul_one, ite_eq_left hχ1, distinctSemiprimeWeight, semiprimeModel]
    rw [hcongr]
    calc
      _ ≤ C₂ * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
        h₂ X ((le_max_right _ _).trans hX) W hWlo hWhi δ hδ hδlo hδhi
      _ ≤ (C₁ + C₂) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hnn
  · have hne : χ ≠ 1 := isPrimitive_ne_one_of_two_le hq2 χ hχ
    have hcongr : relativeSquareEnergy (windowY X ε) δ
        (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
          (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) =
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m * χ m) := by
      apply relativeSquareEnergy_congr
      intro m _
      simp only [ite_eq_right hne, sub_zero, distinctSemiprimeWeight]
    rw [hcongr]
    calc
      _ ≤ C₁ * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
        h₁ X ((le_max_left _ _).trans hX) W hWlo hWhi q hq2 hqP χ hχ δ hδ hδlo hδhi
      _ ≤ (C₁ + C₂) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hnn

example : distinctSemiprimeWeight 4096 (1 / 2) (1 / 6) 9 = 0 := by
  unfold distinctSemiprimeWeight
  rw [ite_eq_left ⟨3, by norm_num⟩]

example : (1 : DirichletCharacter ℂ 1) 7 = 1 := (level_one_eq_one_and_apply 1).2 7

example : (0 : ℝ) ≤ (Real.log (1 / 2) ^ (1 : ℝ)) ^ (-4 : ℤ) :=
  logPower_zpow_neg_four_nonneg (1 / 2) 1

end LeanLab.KumchevLiu2007.BlockSplit628
