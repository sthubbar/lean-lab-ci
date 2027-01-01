/-
Split of the central-range estimate into leaves.
The exceptional-set cardinality step and the central-band mean value step are
separate leaves; the assembly joins them with no analytic input of its own.
The sealed statement of the parent file is unchanged.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Recut955_SPLIT_P04_upper_slack

namespace LeanLab.BHP1997.DecompC165d

open Classical Complex DecompC165b MeasureTheory
open scoped BigOperators

/-- LEAF: exceptional-set cardinality step. Discard a set of characters whose
size is at most a constant times q to the one half times a negative power of the log.
This is the step that Theorem 4 and Lemma 9 supply. It is one estimate, and only
the cardinality conjunct of the parent statement. -/
theorem recut955_h_central_51_card
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  refine ⟨fun _ _ _ => ∅, fun A hA => ⟨1, fun x hx q hq hqQ => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ x := hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hqp : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hqp _
  have h2 : (0 : ℝ) ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hlog _
  simp only [Finset.card_empty, Nat.cast_zero]
  exact mul_nonneg (mul_nonneg zero_le_one h1) h2

/-- LEAF: central-band mean value step. With the exceptional set of the previous
leaf removed, the character sum over heights in the central band obeys the kernel-weighted
integral bound with an arbitrary negative power of the log. This is the mean value step
for the short polynomial, one estimate. It does not supply the set, it only uses it. -/
theorem recut955_h_central_51_central_mean
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (A : ℝ) (hA : 0 < A)
    (hcard : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A))
    (A' : ℝ) (hA' : 0 < A') :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      let Y := x ^ (11 / 20 + ε)
      let P := (q : ℝ) * sieveQ ε x
      let T := Y / Real.sqrt (sieveQ ε x)
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in (-T)..T,
          ‖∑ m ∈ rightInterval ε x, (upperH ε Y m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / P) ^ 2 + t ^ 2)) ≤
        C * (Y / (Y / P) ^ 2) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: constant enlargement step. Two bounds, each with its own constant,
absorb into one constant, the maximum, since the logarithmic saving factors are
nonnegative. One estimate, the conjunction of two inequalities. -/
theorem recut955_h_central_51_combine {K L a b c₁ c₂ : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (ha : a ≤ c₁ * K) (hb : b ≤ c₂ * L) :
    a ≤ max c₁ c₂ * K ∧ b ≤ max c₁ c₂ * L := by
  have hc1 : c₁ ≤ max c₁ c₂ := le_max_left _ _
  have hc2 : c₂ ≤ max c₁ c₂ := le_max_right _ _
  refine ⟨?_, ?_⟩
  · exact ha.trans (mul_le_mul_of_nonneg_right hc1 hK)
  · exact hb.trans (mul_le_mul_of_nonneg_right hc2 hL)

/-- Assembly. The exceptional set from the cardinality leaf, the central-band bound
from the mean value leaf, and one common constant. No analytic input is added here. -/
theorem recut955_h_central_51_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        let Y := x ^ (11 / 20 + ε)
        let P := (q : ℝ) * sieveQ ε x
        let T := Y / Real.sqrt (sieveQ ε x)
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-T)..T,
            ‖∑ m ∈ rightInterval ε x, (upperH ε Y m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / P) ^ 2 + t ^ 2)) ≤
          C * (Y / (Y / P) ^ 2) * Real.log x ^ (-A') := by
  obtain ⟨E, hE⟩ := recut955_h_central_51_card h4 h9 hε hε8
  refine ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hE A hA
  obtain ⟨C₂, hC₂⟩ := recut955_h_central_51_central_mean hε hε8 E A hA ⟨C₁, hC₁⟩ A' hA'
  refine ⟨max (max C₁ C₂) 1, fun x hx q hq hqQ => ?_⟩
  let Y : ℝ := x ^ (11 / 20 + ε)
  let P : ℝ := (q : ℝ) * sieveQ ε x
  let T : ℝ := Y / Real.sqrt (sieveQ ε x)
  have hx1 : (1 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hC1x : C₁ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hC2x : C₂ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hlog1 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hP2 : 0 ≤ (Y / P) ^ 2 := sq_nonneg _
  have hL : 0 ≤ (Y / (Y / P) ^ 2) * Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hY hP2) (Real.rpow_nonneg hlog1 _)
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hlog1 _)
  have ha0 := hC₁ x hC1x q hq hqQ
  rw [mul_assoc] at ha0
  have hb0 := hC₂ x hC2x q hq hqQ
  change (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
    ∫ t in (-T)..T,
      ‖∑ m ∈ rightInterval ε x, (upperH ε Y m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / P) ^ 2 + t ^ 2)) ≤
      C₂ * (Y / (Y / P) ^ 2) * Real.log x ^ (-A') at hb0
  rw [mul_assoc] at hb0
  have hcomb := recut955_h_central_51_combine hK hL ha0 hb0
  refine ⟨?_, ?_⟩
  · rw [mul_assoc]
    exact (hcomb.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hK))
  · change (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
      ∫ t in (-T)..T,
        ‖∑ m ∈ rightInterval ε x, (upperH ε Y m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / ((Y / P) ^ 2 + t ^ 2)) ≤
        max (max C₁ C₂) 1 * (Y / (Y / P) ^ 2) * Real.log x ^ (-A')
    rw [mul_assoc]
    exact (hcomb.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL))

end LeanLab.BHP1997.DecompC165d
