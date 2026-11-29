/-
Pintz and Althöfer page 8, displays 4.14 to 4.16.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.Decomp522a

namespace LeanLab.ExceptionalSet.RamanujanResidual741

open Finset Real AddCircle BG2026.Decomp522a
open PintzAlthofer2026Model PintzAlthofer2026Coef PintzAlthofer2026Tail LeanLab.Routes.R5060

/-- The model coefficient differs from the complete Ramanujan series by a cut integral error and a divisor tail. -/
theorem model_error_series (n P : ℕ) (X : ℝ) (hn : 1 ≤ n)
    (hP : 1 ≤ P) (hX : 0 < X) (h2P : 2 * (P : ℝ) ≤ X) :
    ‖fourierCoeff (LeanLab.ExceptionalSet.PintzAlthofer2026Model.Vfun X P P) (n : ℤ) -
      ((Real.exp (-(n : ℝ) / X) * (n : ℝ) * (∑' q : ℕ, bS n q) : ℝ) : ℂ)‖ ≤
      (∑ q ∈ Icc 1 P, |bS n q| * ((q : ℝ) * X / (2 * Real.pi ^ 2 * P))) +
      ((n : ℝ) * Real.exp (-(n : ℝ) / X)) *
        (12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt P) := by
  have hpartial : ‖(∑ q ∈ Icc 1 P, bS n q) - (∑' q : ℕ, bS n q)‖ ≤ 12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt P := by
    have hPr : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
    have hnorm : Summable (fun i : ℕ => ‖bS n (i + (P + 1))‖) :=
      (singular_terms_summable n hn).comp_injective (by intro i j h; dsimp at h; omega)
    have ht : (∑' i : ℕ, ‖bS n (i + (P + 1))‖) ≤
        12 * (n.divisors.card : ℝ)^2 / Real.sqrt P := by
      apply Real.tsum_le_of_sum_le (fun i => norm_nonneg _)
      intro S
      have hsum : (∑ q ∈ S.image (fun i => i + (P + 1)), ‖bS n q‖) =
          ∑ i ∈ S, ‖bS n (i + (P + 1))‖ :=
        sum_image (by intro i hi j hj h; dsimp at h; omega)
      rw [← hsum]
      calc ∑ q ∈ S.image (fun i => i + (P + 1)), ‖bS n q‖
          ≤ ∑ q ∈ S.image (fun i => i + (P + 1)),
            |LeanLab.HeathBrown1985.ramanujan q n| / (Nat.totient q:ℝ)^2 := by
              apply sum_le_sum
              intro q hq
              rcases mem_image.mp hq with ⟨i, hi, rfl⟩
              simpa only [Real.norm_eq_abs] using abs_bS_le n (i+(P+1)) (by omega)
        _ ≤ _ := tail_sum n hn hPr _ (by
          intro q hq
          rcases mem_image.mp hq with ⟨i, hi, rfl⟩
          exact_mod_cast (show P < i + (P + 1) by omega))
    have hs := (singular_terms_summable n hn).of_norm.sum_add_tsum_nat_add (P + 1)
    have hrange : range (P+1) = insert 0 (Icc 1 P) := by
      ext q
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hrange, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add] at hs
    have heq : (∑ q ∈ Icc 1 P, bS n q) - (∑' q : ℕ, bS n q) =
        -(∑' i : ℕ, bS n (i + (P + 1))) := by
      rw [← hs]
      ring
    rw [heq, norm_neg]
    exact (norm_tsum_le_tsum_norm hnorm).trans ht
  have hPr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let w : ℕ → ℂ := fun q => ((bS n q : ℝ) : ℂ)
  let A : ℝ := (n : ℝ) * Real.exp (-(n : ℝ) / X)
  have hA : 0 ≤ A := by positivity
  have hw : (∑ q ∈ Icc 1 P, w q) = ((∑ q ∈ Icc 1 P, bS n q : ℝ) : ℂ) := by
    simp [w]
  have htail : ‖(A : ℂ) * (∑ q ∈ Icc 1 P, w q) -
      ((Real.exp (-(n : ℝ) / X) * (n : ℝ) * (∑' q : ℕ, bS n q) : ℝ) : ℂ)‖ ≤
      A * (12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt P) := by
    have hid : (A : ℂ) * (∑ q ∈ Icc 1 P, w q) -
        ((Real.exp (-(n : ℝ) / X) * (n : ℝ) * (∑' q : ℕ, bS n q) : ℝ) : ℂ) =
        ((A * ((∑ q ∈ Icc 1 P, bS n q) - (∑' q : ℕ, bS n q)) : ℝ) : ℂ) := by
      rw [hw]
      dsimp [A]
      push_cast
      ring
    rw [hid, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hA]
    exact mul_le_mul_of_nonneg_left (hpartial) hA
  rw [LeanLab.ExceptionalSet.PintzAlthofer2026Model.fourierCoeff_Vfun hX hPr.le h2P]
  have hb := LeanLab.ExceptionalSet.PintzAlthofer2026Beta.vTrunc_approx hX hPr hnr P w
  have hnorm : (∑ q ∈ Icc 1 P, ‖w q‖ * ((q : ℝ) * X / (2 * Real.pi ^ 2 * P))) =
      ∑ q ∈ Icc 1 P, |bS n q| * ((q : ℝ) * X / (2 * Real.pi ^ 2 * P)) := by
    simp [w, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hb
  calc
    _ ≤ ‖LeanLab.ExceptionalSet.PintzAlthofer2026Beta.vTrunc X P P w n -
        (A : ℂ) * ∑ q ∈ Icc 1 P, w q‖ +
      ‖(A : ℂ) * (∑ q ∈ Icc 1 P, w q) -
        ((Real.exp (-(n : ℝ) / X) * (n : ℝ) * (∑' q : ℕ, bS n q) : ℝ) : ℂ)‖ := by
          simpa only [dist_eq_norm] using dist_triangle
            (LeanLab.ExceptionalSet.PintzAlthofer2026Beta.vTrunc X P P w n)
            ((A : ℂ) * ∑ q ∈ Icc 1 P, w q)
            (((Real.exp (-(n : ℝ) / X) * (n : ℝ) * (∑' q : ℕ, bS n q) : ℝ) : ℂ))
    _ ≤ _ := add_le_add hb htail

#print axioms model_error_series

end LeanLab.ExceptionalSet.RamanujanResidual741
