/-
P0069 pages 43, 44 and 52. Principal part of display 1.9 on page 3.
DOI 10.1017/cbo9780511526091.004.

The Perron residual uses the principal moment from display 5.2. The two
reference errors use displays 5.22 and 5.23. The lab restricts the integer
center to J and uses the established clipped normalization of its coefficient.
The assembly takes the two reference estimates as explicit inputs. Their
existing source module also builds the density certificates.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DQLeaf518Split
import LeanLab.BHP1997.SPLIT_P01_lower_exceptional

namespace LeanLab.BHP1997.SplitP01

open Classical Complex MeasureTheory DecompC165b DecompC165d LowerShortC165

/-- P0069 page 43 Lemma 29. Evaluate the lower polynomial at the principal character. -/
private noncomputable def principalPolynomial (ω : ℝ → ℝ) (ε x : ℝ) (q : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ rightInterval ε x, (lowerShortWeight ω ε x m : ℂ) *
    (1 : DirichletCharacter ℂ q) (m : ZMod q) /
      (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)

/-- P0069 page 43 Lemma 29. The principal Perron integral W at the short shift. -/
private noncomputable def perronW (ω : ℝ → ℝ) (ε x : ℝ) (q : ℕ) (y z : ℝ) : ℂ :=
  let T := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
    principalPolynomial ω ε x q t *
      ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)

/-- P0069 page 52 display 5.21. Use the lab's power y to s in H. -/
private noncomputable def perronH (ω : ℝ → ℝ) (ε x : ℝ) (q : ℕ) (y : ℝ) : ℂ :=
  let T := Real.exp (Real.log x ^ (1 / 3 : ℝ))
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
    principalPolynomial ω ε x q t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)


/-- LEAF MEDIUM. P0069 pages 43, 44 and 52, displays 5.4 and 5.18.
CONDITIONAL on the principal height moment of display 5.2 for the lab
coefficient. The principal character can be erased from the short sum by
principal_window_sum_eq and cancellation of the common center.
Use Prep1121LowExc.leaf_char_principal for
the square bound, Prep1121LowExc.leaf_error_arith for its error and
DQLeaf518Split.leaf_lemma29_integrable for integrability. -/
theorem leaf_P01_principal_perron_residual
    (h52 : type_of% @DQLeaf518Split.leaf_518_M1)
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hzω : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      ∀ z : ℝ, ((q : ℝ) * sieveQ ε x) / (6 * Y) ≤ z →
        z ≤ 6 * q * sieveQ ε x / Y →
        let S := fun y : ℝ => ∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (lowerShortWeight ω ε x m : ℂ)
        IntervalIntegrable (fun y => ‖S y - perronW ω ε x q y z‖ ^ 2)
            volume (Y / 2) (3 * Y) ∧
          (∫ y in (Y / 2)..(3 * Y), ‖S y - perronW ω ε x q y z‖ ^ 2) ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) := by
  sorry

/-- LEAF EASY. P0069 page 52, the last step from displays 5.18, 5.23 and
5.22 in the principal case. Integrate the squared three-term triangle
inequality on an ordered interval. The pointwise bound is
LowerShortMeanSquare.norm_add3_sq_le. -/
theorem leaf_P01_principal_three_errors {a b : ℝ} (hab : a ≤ b)
    (S W H N : ℝ → ℂ)
    (hSW : IntervalIntegrable (fun y => ‖S y - W y‖ ^ 2) volume a b)
    (hWH : IntervalIntegrable (fun y => ‖W y - H y‖ ^ 2) volume a b)
    (hHN : IntervalIntegrable (fun y => ‖H y - N y‖ ^ 2) volume a b) :
    (∫ y in a..b, ‖S y - N y‖ ^ 2) ≤
      3 * (∫ y in a..b, ‖S y - W y‖ ^ 2) +
      3 * (∫ y in a..b, ‖W y - H y‖ ^ 2) +
      3 * (∫ y in a..b, ‖H y - N y‖ ^ 2) := by
  sorry

/-- Page 3 display 1.9 from the principal estimates on page 52.
CONDITIONAL on the Perron residual and three-error leaves, the display 5.2
moment and the reference bounds of displays 5.22 and 5.23. The existing
proofs of these bounds are step_522 and step_523 in DQLowerExceptionalMeanSquare. -/
theorem p01_principal_window_of_inputs
    (hResidual : type_of% @leaf_P01_principal_perron_residual)
    (hThree : type_of% @leaf_P01_principal_three_errors)
    (h52 : type_of% @DQLeaf518Split.leaf_518_M1)
    (h522 : ∀ (_ : Thm4.Theorem4Paper) (_ : MeanValue132.Lemma9) (ω : ℝ → ℝ)
    (_ : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (_ : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (_ : 0 < ε) (_ : ε ≤ 1/10^8),
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          IntervalIntegrable (fun y => ‖z * perronH ω ε x q y -
              ∑ _m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2) volume
            (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖z * perronH ω ε x q y -
                ∑ _m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                  ((lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)) : ℝ) : ℂ)‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (h523 : ∀ (ω : ℝ → ℝ)
    (_ : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (_ : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (_ : 0 < ε) (_ : ε ≤ 1/10^8),
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          IntervalIntegrable (fun y => ‖perronW ω ε x q y z - z * perronH ω ε x q y‖ ^ 2)
            volume (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)) ∧
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖perronW ω ε x q y z - z * perronH ω ε x q y‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    type_of% @leaf_P01_principal_window := by
  intro h4 h9 ω hω hzω ε hε hε8 A hA
  obtain ⟨Cperron, hperron⟩ := hResidual
    h52 h4 h9 ω hω hzω hε hε8 A hA
  obtain ⟨Creference, hreference⟩ := h522 h4 h9 ω hω hzω hε hε8 A hA
  obtain ⟨Clinear, hlinear⟩ := h523 ω hω hzω hε hε8 A hA
  let B := max (max Cperron Creference) (max Clinear 1)
  have hperronB : Cperron ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hreferenceB : Creference ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hlinearB : Clinear ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB : 1 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨9 * B, fun x hx q hq hqQ z hzlo hzhi => ?_⟩
  have hBx : B ≤ x := by linarith
  have hx1 : 1 ≤ x := hB.trans hBx
  let Y := x ^ (11 / 20 + ε)
  let R := ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A)
  let S := fun y : ℝ => ∑ m ∈ (rightInterval ε x).filter
    (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
    (lowerShortWeight ω ε x m : ℂ)
  let N := fun y : ℝ => ∑ m ∈ (rightInterval ε x).filter
    (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
    ((lowerV0 ω ε / Real.log Y : ℝ) : ℂ)
  have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (sq_nonneg _) hY)
    (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  obtain ⟨hiP, hP⟩ := hperron x (hperronB.trans hBx) q hq hqQ z hzlo hzhi
  obtain ⟨hiH, hH⟩ := hreference x (hreferenceB.trans hBx) q hq hqQ z hzlo hzhi
  obtain ⟨hiW, hW⟩ := hlinear x (hlinearB.trans hBx) q hq hqQ z hzlo hzhi
  have hscale {D : ℝ} (hD : D ≤ B) :
      D * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * Real.log x ^ (-A) ≤ B * R := by
    simpa only [R, mul_assoc] using mul_le_mul_of_nonneg_right hD hR
  have hP' : (∫ y in (Y / 2)..(3 * Y), ‖S y - perronW ω ε x q y z‖ ^ 2) ≤ B * R :=
    hP.trans (hscale hperronB)
  have hH' : (∫ y in (Y / 2)..(3 * Y), ‖z * perronH ω ε x q y - N y‖ ^ 2) ≤ B * R :=
    hH.trans (hscale hreferenceB)
  have hW' : (∫ y in (Y / 2)..(3 * Y), ‖perronW ω ε x q y z - z * perronH ω ε x q y‖ ^ 2)
      ≤ B * R :=
    hW.trans (hscale hlinearB)
  have hwindow : (∫ y in (Y / 2)..(3 * Y), ‖S y - N y‖ ^ 2) ≤ 9 * B * R := by
    have hsplit := hThree (a := Y / 2) (b := 3 * Y)
      (by linarith) S (fun y => perronW ω ε x q y z) (fun y => z * perronH ω ε x q y)
      N hiP hiW hiH
    linarith
  have hsum (y : ℝ) :
      (∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((lowerShortWeight ω ε x m : ℂ) - lowerV0 ω ε / Real.log Y)) = S y - N y := by
    simp only [S, N, Complex.ofReal_div, Finset.sum_sub_distrib]
  change (∫ y in (Y / 2)..(3 * Y),
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
      ((lowerShortWeight ω ε x m : ℂ) - lowerV0 ω ε / Real.log Y)‖ ^ 2) ≤ _
  simp_rw [hsum]
  simpa only [Y, R, mul_assoc] using hwindow

/-- The principal step of display 1.9 with its exact sealed conclusion.
CONDITIONAL on the two principal leaves, the lab display 5.2 moment and
the two reference estimates from displays 5.22 and 5.23. -/
theorem p01_principal_window_assembled :
    type_of% (p01_principal_window_of_inputs @leaf_P01_principal_perron_residual
      @leaf_P01_principal_three_errors @DQLeaf518Split.leaf_518_M1) :=
  p01_principal_window_of_inputs @leaf_P01_principal_perron_residual
    @leaf_P01_principal_three_errors @DQLeaf518Split.leaf_518_M1

end LeanLab.BHP1997.SplitP01
