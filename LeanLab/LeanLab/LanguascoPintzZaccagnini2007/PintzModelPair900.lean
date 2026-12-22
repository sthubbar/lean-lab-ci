import LeanLab.LanguascoPintzZaccagnini2007.PintzSingularSeries855

/-!
Pintz 2018 page 7, display 2.2, and page 32, display 10.4.
At one denominator the squared mode model gives exactly the native pair coefficient.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory intervalIntegral
open scoped Classical

/-- Summing the two cell coefficients against the phase of the target gives the
native arithmetic coefficient of the pair. A character vanishes off the units. -/
theorem pintz_reduced_residue_coefficient900 {q r s : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s) (m : ℤ) :
    let A := (Icc 1 q).filter fun a => a.Coprime q
    let bχ (a : ℕ) := if h : r ∣ q then
      pintzCsum1129 (DirichletCharacter.changeLevel h χ⁻¹) 1 *
        DirichletCharacter.changeLevel h χ (a : ZMod q) / (q.totient : ℂ) else 0
    let bψ (a : ℕ) := if h : s ∣ q then
      pintzCsum1129 (DirichletCharacter.changeLevel h ψ⁻¹) 1 *
        DirichletCharacter.changeLevel h ψ (a : ZMod q) / (q.totient : ℂ) else 0
    (∑ a ∈ A, bχ a * bψ a * phase131 ((a : ℝ) * (-m : ℤ) / q)) =
      pintzCterm1129 χ ψ q m := by
  intro A bχ bψ
  by_cases hr : r ∣ q
  · by_cases hs : s ∣ q
    · let χq := DirichletCharacter.changeLevel hr χ
      let ψq := DirichletCharacter.changeLevel hs ψ
      let c := ((q.totient : ℂ) ^ 2)⁻¹ *
        pintzCsum1129 (DirichletCharacter.changeLevel hr χ⁻¹) 1 *
        pintzCsum1129 (DirichletCharacter.changeLevel hs ψ⁻¹) 1
      have hA : (∑ a ∈ A, (χq * ψq) (a : ZMod q) * phase131 ((a : ℝ) * (-m : ℤ) / q)) =
          pintzCsum1129 (χq * ψq) (-m) := by
        unfold pintzCsum1129 A
        rw [sum_filter]
        refine sum_congr rfl fun a _ => ?_
        by_cases ha : a.Coprime q
        · rw [ite_eq_left ha]
        · have hnu : ¬ IsUnit (a : ZMod q) := fun h => ha ((ZMod.isUnit_iff_coprime a q).1 h)
          rw [ite_eq_right ha, MulChar.map_nonunit _ hnu, zero_mul]
      calc
        _ = c * ∑ a ∈ A, (χq * ψq) (a : ZMod q) * phase131 ((a : ℝ) * (-m : ℤ) / q) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro a _
          simp only [bχ, bψ, dite_eq_left hr, dite_eq_left hs, c, χq, ψq, MulChar.mul_apply]
          ring
        _ = _ := by
          rw [hA]
          simp only [pintzCterm1129, dite_eq_left (And.intro hr hs), c, χq, ψq]
          ring
    · simp [bψ, hs, pintzCterm1129]
  · simp [bχ, hr, pintzCterm1129]

/-- For a fixed denominator, the integral of the squared continuous mode sum
over the reduced cells is the sum over ordered pairs with the native coefficients.
The coordinate on each cell is its displacement from the reduced fraction. -/
theorem pintz_fixed_modulus_model900 {q K : ℕ} [NeZero q]
    (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (u : Fin (K + 1) → ℝ → ℂ) (hu : ∀ i, Continuous (u i)) (m : ℤ) (δ : ℝ) :
    let A := (Icc 1 q).filter fun a => a.Coprime q
    let b (i : Fin (K + 1)) (a : ℕ) := if h : (z i).1 ∣ q then
      pintzCsum1129 (DirichletCharacter.changeLevel h (z i).2.1⁻¹) 1 *
        DirichletCharacter.changeLevel h (z i).2.1 (a : ZMod q) / (q.totient : ℂ) else 0
    (∑ a ∈ A, ∫ η in -δ..δ, (∑ i, elazSign1762 i * b i a * u i η) ^ 2 *
        phase131 (-(m * ((a : ℝ) / q + η)))) =
      ∑ i, ∑ j, elazSign1762 i * elazSign1762 j * pintzCterm1129 (z i).2.1 (z j).2.1 q m *
        ∫ η in -δ..δ, u i η * u j η * phase131 (-(m * η)) := by
  intro A b
  let f (i j : Fin (K + 1)) (η : ℝ) := u i η * u j η * phase131 (-(m * η))
  let c (a : ℕ) (i j : Fin (K + 1)) := elazSign1762 i * elazSign1762 j *
    (b i a * b j a * phase131 ((a : ℝ) * (-m : ℤ) / q))
  have hc (a i j) : Continuous (fun η => c a i j * f i j η) := by
    dsimp [f, phase131]
    fun_prop (disch := exact hu _)
  have hp (a : ℕ) (η : ℝ) : phase131 (-(m * ((a : ℝ) / q + η))) =
      phase131 ((a : ℝ) * (-m : ℤ) / q) * phase131 (-(m * η)) := by
    unfold phase131
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpoint (a : ℕ) (η : ℝ) :
      (∑ i, elazSign1762 i * b i a * u i η) ^ 2 * phase131 (-(m * ((a : ℝ) / q + η))) =
        ∑ i, ∑ j, c a i j * f i j η := by
    rw [hp]
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp [c, f]
    ring
  calc
    _ = ∑ a ∈ A, ∑ i, ∑ j, c a i j * ∫ η in -δ..δ, f i j η := by
      refine sum_congr rfl fun a _ => ?_
      simp only [hpoint]
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · simp only [intervalIntegral.integral_const_mul]
        · exact fun j _ => (hc a i j).intervalIntegrable _ _
      · exact fun i _ => (continuous_finsetSum _ (fun j _ => hc a i j)).intervalIntegrable _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul]
      unfold c
      rw [← mul_sum]
      rw [pintz_reduced_residue_coefficient900 (q := q) (z i).2.1 (z j).2.1 m]

#print axioms pintz_reduced_residue_coefficient900
#print axioms pintz_fixed_modulus_model900

end LeanLab.LPZ2007
