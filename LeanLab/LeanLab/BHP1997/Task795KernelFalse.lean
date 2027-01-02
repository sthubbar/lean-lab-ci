/-
Audit of the lab's crossed kernel equality on the route to P0069 page 8 display 2.10.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_schur_kernel_comparison561
import LeanLab.BHP1997.Decomp512a

namespace LeanLab.BHP1997.Task795

open Classical MeasureTheory Set Decomp561d Decomp561e
open scoped BigOperators

/-- P0069 page 8 display 2.10, counterexample to the lab's crossed kernel equality.
With epsilon equal to 9/20 and x equal to 2 the kernel is constant on the full
period. Two adjacent Fourier modes give fourth moment six and second moment two.
The refuted equality is the retired leaf `leaf_kernel_double_integral_transpose561`, written
out here since that leaf is replaced by the proved `leaf_kernel_double_integral_swap561`. -/
theorem crossed_kernel_transpose_false :
    ¬ ∀ (ε D x : ℝ) (a b : ℕ → ℂ),
    (∫ t in minor512 ε D x, ∫ s in minor512 ε D x,
        ‖polynomial512 (Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊) a t‖ ^ 2 *
          ‖polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) b t‖ ^ 2 *
            kernelWeight561 (x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))) (t - s)) =
      (∫ t in minor512 ε D x, ∫ s in minor512 ε D x,
        ‖polynomial512 (Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊) a t‖ ^ 2 *
          ‖polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) b s‖ ^ 2 *
            kernelWeight561 (x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))) (t - s)) := by
  intro h
  let ε : ℝ := 9 / 20
  let s : Set ℝ := Ioc 0 1
  let a : ℕ → ℂ := fun _ => 1
  let C : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)
  let H : ℝ := (2 : ℝ) ^ C
  have hY : length512 ε 2 = 2 := by
    unfold length512 ε
    rw [show (11 / 20 + 9 / 20 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hH0 : 0 < H := Real.rpow_pos_of_pos (by norm_num) _
  have hH2 : H ≤ 2 := by
    calc
      H ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [C])
      _ = 2 := Real.rpow_one _
  have ho : order512 ε 2 = 0 := by
    unfold order512
    rw [hY]
    change ⌊H ^ (1 / 2 : ℝ) / 2⌋₊ = 0
    apply Nat.floor_eq_zero.mpr
    have hh : H ^ (1 / 2 : ℝ) < 2 := by
      calc
        _ ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hH0.le hH2 (by norm_num)
        _ < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        _ = _ := Real.rpow_one _
    linarith
  have hminor : minor512 ε 0 2 = s := by
    simp [minor512, major512, period512, ho, s]
  have hK (u : ℝ) : kernelWeight561 H u = H := by
    unfold kernelWeight561
    split_ifs with hf
    · rfl
    · apply min_eq_left
      have hp : 0 < ‖((2 * u : ℝ) : AddCircle (1 : ℝ))‖ := lt_of_le_of_ne (norm_nonneg _) (fun hz => hf hz.symm)
      have hu : ‖((2 * u : ℝ) : AddCircle (1 : ℝ))‖ ≤ 1 / 2 := by
        simpa using AddCircle.norm_le_half_period (p := (1 : ℝ))
          (x := ((2 * u : ℝ) : AddCircle (1 : ℝ))) (by norm_num)
      exact (le_div_iff₀ hp).mpr (by nlinarith [mul_le_mul hH2 hu hp.le (by norm_num : (0 : ℝ) ≤ 2)])
  let S₁ : Finset ℕ := {1, 2}
  let S₂ : Finset ℕ := {3, 4}
  let P (t : ℝ) := ‖polynomial512 S₁ a t‖ ^ 2
  have hS₁ : Finset.Ioc ⌊(2 : ℝ) - 2 * length512 ε 2⌋₊ ⌊(2 : ℝ)⌋₊ = S₁ := by
    rw [hY]
    norm_num [S₁, Nat.floor_eq_zero]
    decide
  have hS₂ : Finset.Ioc ⌊length512 ε 2⌋₊ ⌊2 * length512 ε 2⌋₊ = S₂ := by
    rw [hY]
    norm_num [S₂]
    decide
  have hnorm (t : ℝ) : ‖polynomial512 S₂ a t‖ ^ 2 = P t := by
    let e (n : ℤ) := @fourier 1 n (t : AddCircle (1 : ℝ))
    have hs : polynomial512 S₂ a t = e 2 * polynomial512 S₁ a t := by
      simp only [polynomial512, S₂, S₁, a, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4),
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), one_mul, Nat.cast_ofNat]
      change e 3 + e 4 = e 2 * (e 1 + e 2)
      have h3 : e 3 = e 2 * e 1 := fourier_add (m := 2) (n := 1)
      have h4 : e 4 = e 2 * e 2 := fourier_add (m := 2) (n := 2)
      rw [h3, h4, mul_add]
    rw [hs, norm_mul]
    have hunit : ‖e 2‖ = 1 := by
      dsimp only [e]
      rw [fourier_apply, Circle.norm_coe]
    rw [hunit, one_mul]
  have hP (t : ℝ) : P t ^ 2 =
      ‖polynomial512 ({2, 3, 4} : Finset ℕ) (fun k => if k = 3 then 2 else 1) t‖ ^ 2 := by
    let e (n : ℤ) := @fourier 1 n (t : AddCircle (1 : ℝ))
    have hs : polynomial512 ({2, 3, 4} : Finset ℕ) (fun k => if k = 3 then 2 else 1) t =
        polynomial512 S₁ a t ^ 2 := by
      have hmem : (2 : ℕ) ∉ ({3, 4} : Finset ℕ) := by decide
      simp only [polynomial512, S₁, a, Finset.sum_insert hmem,
        Finset.sum_pair (by decide : (3 : ℕ) ≠ 4), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
        show ¬ (2 : ℕ) = 3 by decide, show ¬ (4 : ℕ) = 3 by decide, ite_true, ite_false,
        one_mul, Nat.cast_ofNat]
      change e 2 + (2 * e 3 + e 4) = (e 1 + e 2) ^ 2
      have h3 : e 3 = e 1 * e 2 := fourier_add (m := 1) (n := 2)
      have h4 : e 4 = e 2 * e 2 := fourier_add (m := 2) (n := 2)
      have h2 : e 2 = e 1 * e 1 := fourier_add (m := 1) (n := 1)
      rw [h3, h4]
      nth_rw 1 [h2]
      ring
    rw [hs, norm_pow]
  have hp2 : (∫ t in s, P t) = 2 := by
    have hn := Section2MS.parseval512 S₁ a 0
    rw [zero_add, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hn
    norm_num [s, P, S₁, a, Decomp561d.polynomial512, Section2MS.polynomial512, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hn ⊢
    exact hn
  have hp4 : (∫ t in s, P t ^ 2) = 6 := by
    have hn := Section2MS.parseval512 {2, 3, 4} (fun k => if k = 3 then 2 else 1) 0
    rw [zero_add, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hn
    have hmem : (2 : ℕ) ∉ ({3, 4} : Finset ℕ) := by decide
    norm_num [Finset.sum_insert hmem, Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)] at hn
    simpa only [s, hP, Decomp561d.polynomial512, Section2MS.polynomial512] using hn
  have hE := h ε 0 2 a a
  have hH : (2 : ℝ) ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) = H := by
    unfold ε H C
    congr 1
    ring
  rw [hminor, hS₁, hS₂, hH] at hE
  simp_rw [hnorm, hK] at hE
  change (∫ t in s, ∫ _ : ℝ in s, P t * P t * H) =
    (∫ t in s, ∫ u in s, P t * P u * H) at hE
  have hconst (t : ℝ) : (∫ _ : ℝ in s, P t * P t * H) = P t ^ 2 * H := by
    simp [s, pow_two]
  have hprod (t : ℝ) : (∫ u in s, P t * P u * H) = P t * (2 * H) := by
    simp_rw [show ∀ u, P t * P u * H = P u * (P t * H) from fun u => by ring]
    rw [integral_mul_const, hp2]
    ring
  simp_rw [hconst, hprod] at hE
  rw [integral_mul_const, integral_mul_const, hp4, hp2] at hE
  nlinarith

end LeanLab.BHP1997.Task795
