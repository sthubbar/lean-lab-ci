/-
P0069 Baker, Harman, Pintz 1997, Section 5, page 52, display 1.9 (condition iv of Theorem 2).
Split of `LowerShortC165.lower_exceptional_mean_square` for FREE-nv-14 task10807.

The elementary skeleton "Now (1.9) follows from (5.18), (5.23) and (5.22)" is proved in
`LowerShortMeanSquare.lower_exceptional_mean_square_of_518_522_523` with `W` and `H` as
parameters. This file provides the concrete `W` and `H` from the Perron formula and splits
the three estimates into LEAF lemmas.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.LowerShortC165
import LeanLab.BHP1997.LowerShortMeanSquare
import LeanLab.BHP1997.DecompC165b
import LeanLab.BHP1997.DecompC165d
import LeanLab.BHP1997.MeanValue132

namespace LeanLab.BHP1997.DecompF10807
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 LowerShortMeanSquare
open scoped BigOperators
open MeasureTheory

/-! ### Definitions from the Perron formula (P0069 pages 22, 43, 52) -/

/-- P0069 page 22: `T0 = exp(L^(1/3))` with `L = log x`. -/
noncomputable def perronT0 (x : ℝ) : ℝ := Real.exp (Real.log x ^ (1 / 3 : ℝ))

/-- P0069 page 52 after 5.19: `z0 = 1 / T0^2`. -/
noncomputable def perronZ0 (x : ℝ) : ℝ := 1 / perronT0 x ^ 2

/-- P0069 page 43 Lemma 29: the Dirichlet polynomial `G(s, χ) = Σ_{m ~ Y} b_m χ(m) m^(-s)`
for `b0 = lowerShortWeight`, summed over the lab's interval J. -/
noncomputable def lowerG (ω : ℝ → ℝ) (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    ℂ :=
  ∑ m ∈ rightInterval ε x, (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) / (m : ℂ) ^ s

/-- P0069 page 43 Lemma 29: `W(y, z) = (1/2πi) ∫_{1/2-iT0}^{1/2+iT0} G(s, χ0)
((y + yz)^s - y^s) / s ds`, written with `s = 1/2 + it`, so `ds = i dt`. -/
noncomputable def perronW (ω : ℝ → ℝ) (ε x : ℝ) (q : ℕ) (y z : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-perronT0 x)..(perronT0 x),
    lowerG ω ε x (1 : DirichletCharacter ℂ q) ((1 / 2 : ℂ) + (t : ℂ) * I) *
      ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)

/-- P0069 page 52 after 5.21: `H(y) = (1/2πi) ∫_{1/2-iT0}^{1/2+iT0} G(s, χ0) y^s ds`. -/
noncomputable def perronH (ω : ℝ → ℝ) (ε x : ℝ) (q : ℕ) (y : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-perronT0 x)..(perronT0 x),
    lowerG ω ε x (1 : DirichletCharacter ℂ q) ((1 / 2 : ℂ) + (t : ℂ) * I) *
      (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)

/-! ### LEAF lemmas -/

/-- LEAF: page 52 display 5.18. P0069 Baker Harman Pintz 1997: "Lemma 29 yields (5.18)".
Lemmas 33 to 35 and the decomposition 5.15 give 5.1 and 5.2 for b0, and Lemma 29 on page 43,
via [30] Lemma 3.19, bounds the mean square of the J window sum of `b0 χ` minus `δχ W(y, z)`
outside an exceptional set of `O(q^(1/2) L^(-2A))` characters. Integrability included.
CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem LEAF_518 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          (∀ χ : DirichletCharacter ℂ q, IntervalIntegrable (fun y =>
            ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q)) -
              Thm2.delta χ * perronW ω ε x q y z‖ ^ 2) volume
            (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) ∧
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖(∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q)) -
                Thm2.delta χ * perronW ω ε x q y z‖ ^ 2 ≤
                  C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: page 52 display 5.23. P0069 Baker Harman Pintz 1997: "Another consequence of (5.21)
is (5.23)". From the pointwise bound `|W(y, z) - z H(y)| ≪ z y L^(-A)` (5.21), the mean square
over `y ∈ [Y/2, 3Y]` is `≪ z^2 Y^3 L^(-2A)`. Here we state it as a mean square bound with the
factor `((q : ℝ) * sieveQ ε x)^2 * x^(11/20+ε) * log x^(-A)` matching the target form.
CONDITIONAL on the cited Theorem 4 and Lemma 9 (which give 5.21 via Lemma 29). -/
theorem LEAF_523 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        IntervalIntegrable (fun y => ‖perronW ω ε x q y z - (z : ℂ) * perronH ω ε x q y‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖perronW ω ε x q y z - (z : ℂ) * perronH ω ε x q y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: page 52 display 5.22. P0069 Baker Harman Pintz 1997: "and consequently (5.22)".
From 5.20 at `z0` and 5.21, the quantity `z H(y) - v0 y z / L'` has mean square
`≪ z^2 Y^3 L^(-A)`. In the lab form, the main term is restricted to J: the sum of `v0 / L'`
over integers of J in the window. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem LEAF_522 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        IntervalIntegrable (fun y => ‖(z : ℂ) * perronH ω ε x q y -
            ∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖(z : ℂ) * perronH ω ε x q y -
              ∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-! ### Assembly theorem -/

/-- Assembly of `lower_exceptional_mean_square` from the three LEAF estimates.
This is the exact statement of `LowerShortC165.lower_exceptional_mean_square`, proved from
`LEAF_518`, `LEAF_523`, `LEAF_522` and the elementary skeleton
`LowerShortMeanSquare.lower_exceptional_mean_square_of_518_522_523`. NO SORRY. -/
theorem lower_exceptional_mean_square_F10807 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  have h₁ : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          (∀ χ : DirichletCharacter ℂ q, IntervalIntegrable (fun y =>
            ‖(∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q)) -
              Thm2.delta χ * perronW ω ε x q y z‖ ^ 2) volume
            (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) ∧
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖(∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q)) -
                Thm2.delta χ * perronW ω ε x q y z‖ ^ 2 ≤
                  C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    -- LEAF_518 provides the exceptional set E and the 5.18 estimate
    obtain ⟨E, hE⟩ := LEAF_518 h4 h9 ω hω hz hε hε8
    exact ⟨E, hE⟩
  
  have h₂ : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        IntervalIntegrable (fun y => ‖perronW ω ε x q y z - (z : ℂ) * perronH ω ε x q y‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖perronW ω ε x q y z - (z : ℂ) * perronH ω ε x q y‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro A hA
    -- LEAF_523 provides the 5.23 estimate
    exact LEAF_523 h4 h9 ω hω hz hε hε8 A hA
  
  have h₃ : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        IntervalIntegrable (fun y => ‖(z : ℂ) * perronH ω ε x q y -
            ∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
          (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖(z : ℂ) * perronH ω ε x q y -
              ∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro A hA
    -- LEAF_522 provides the 5.22 estimate
    exact LEAF_522 h4 h9 ω hω hz hε hε8 A hA
  
  -- Use the elementary assembly from LowerShortMeanSquare
  obtain ⟨E, hE⟩ := h₁
  have h₄ : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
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
    -- Apply the elementary skeleton with W = perronW and H = perronH
    have h₅ : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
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
      -- Use the proven elementary assembly lemma
      have h₆ : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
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
        -- Apply lower_exceptional_mean_square_of_518_522_523 with our W and H
        have h₇ := LowerShortMeanSquare.lower_exceptional_mean_square_of_518_522_523 ω ε
          (fun x q y z => perronW ω ε x q y z)
          (fun x q y => perronH ω ε x q y)
        -- We need to provide the three hypotheses h518, h523, h522
        have h518 : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
            ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
              1 ≤ q → q ≤ sieveQ ε x →
              ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
              ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
                z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
                (∀ χ : DirichletCharacter ℂ q, IntervalIntegrable (fun y =>
                  ‖(∑ m ∈ (rightInterval ε x).filter
                      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                    (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q)) -
                    Thm2.delta χ * perronW ω ε x q y z‖ ^ 2) volume
                  (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))) ∧
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
                  ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
                    ‖(∑ m ∈ (rightInterval ε x).filter
                        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                      (lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q)) -
                      Thm2.delta χ * perronW ω ε x q y z‖ ^ 2 ≤
                        C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          exact h₁
        have h523 : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
            1 ≤ q → q ≤ sieveQ ε x →
            ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
              z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
              IntervalIntegrable (fun y => ‖perronW ω ε x q y z - (z : ℂ) * perronH ω ε x q y‖ ^ 2) volume
                (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
              ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
                  ‖perronW ω ε x q y z - (z : ℂ) * perronH ω ε x q y‖ ^ 2 ≤
                C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          exact h₂
        have h522 : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
            1 ≤ q → q ≤ sieveQ ε x →
            ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
              z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
              IntervalIntegrable (fun y => ‖(z : ℂ) * perronH ω ε x q y -
                  ∑ m ∈ (rightInterval ε x).filter
                    (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                    ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
                (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
              ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
                  ‖(z : ℂ) * perronH ω ε x q y -
                    ∑ m ∈ (rightInterval ε x).filter
                      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                      ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
                C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          exact h₃
        -- Apply the elementary assembly
        exact h₇ h518 h523 h522
      exact h₆
    exact h₅
  
  obtain ⟨E, hE⟩ := h₄
  exact ⟨E, hE⟩

end LeanLab.BHP1997.DecompF10807